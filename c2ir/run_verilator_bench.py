#!/usr/bin/env python3
"""Build Track 1, lint all modules, and compare native and Verilated cycles."""

import argparse
from itertools import zip_longest
import json
import math
import os
from pathlib import Path
import shlex
import subprocess
import sys
import time

from parse_c_to_ir import MODULES, ROOT, SIZES, VARIANTS, write_json

SCRIPT_DIR = Path(__file__).resolve().parent
BENCH_SIZES = (16, 32, 64)

HARNESS = r"""
#include "@MODEL@.h"
#include "verilated.h"

#include <charconv>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <string>
#include <string_view>

namespace {

constexpr int n = @N@;
constexpr int idx_width = @IDX_W@;
constexpr uint64_t checksum_seed = 14695981039346656037ULL;
constexpr uint64_t checksum_multiplier = 1099511628211ULL;

uint64_t pack(const @MODEL@ &dut) {
    uint64_t word = uint64_t(dut.grant_valid) |
                    (uint64_t(dut.grant_idx) << 1) |
                    (uint64_t(dut.free_count) << 7) |
                    (uint64_t(dut.alloc_ok) << 14);
    for (int k = 0; k < 4; k++) {
        const uint64_t index = (uint64_t(dut.alloc_idx) >> (idx_width * k)) &
                               ((uint64_t(1) << idx_width) - 1);
        word |= index << (18 + 6 * k);
    }
    return word;
}

uint64_t cycles_from(std::string_view text) {
    uint64_t cycles = 0;
    const auto parsed = std::from_chars(text.data(), text.data() + text.size(), cycles);
    if (parsed.ec != std::errc{} || parsed.ptr != text.data() + text.size() || cycles == 0) {
        throw std::runtime_error("expected a positive cycle count");
    }
    return cycles;
}

}  // namespace

int main(int argc, char **argv) {
    try {
        if (argc != 3) {
            throw std::runtime_error("usage: model CYCLES TRACE_PATH_OR_DASH");
        }
        const uint64_t cycles = cycles_from(argv[1]);
        const std::string_view trace_path(argv[2]);
        const bool dump = trace_path != "-";
        std::ofstream trace;
        if (dump) {
            trace.open(argv[2], std::ios::binary);
            if (!trace) {
                throw std::runtime_error("cannot open Verilator trace");
            }
            trace << std::hex << std::setfill('0');
        }

        VerilatedContext context;
        context.threads(1);
        @MODEL@ dut(&context);
        dut.rst = 1;
        dut.clk = 0;
        dut.eval();
        dut.clk = 1;
        dut.eval();
        dut.clk = 0;
        dut.rst = 0;
        dut.eval();

        uint64_t checksum = checksum_seed;
        const auto start = std::chrono::steady_clock::now();
        for (uint64_t cycle = 0; cycle < cycles; cycle++) {
            const uint64_t word = pack(dut);
            checksum = (checksum ^ word) * checksum_multiplier;
            if (dump) {
                trace << std::setw(16) << word << '\n';
            }
            dut.clk = 1;
            dut.eval();
            dut.clk = 0;
            dut.eval();
        }
        const double wall_s =
            std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
        dut.final();

        if (dump) {
            trace.close();
            if (!trace) {
                throw std::runtime_error("cannot write Verilator trace");
            }
        }

        const double kips = wall_s > 0 ? static_cast<double>(cycles) / wall_s / 1000 : 0;
        std::cout << std::setprecision(17)
                  << "{\"N\":" << n << ",\"cycles\":" << cycles
                  << ",\"wall_s\":" << wall_s << ",\"kips\":" << kips
                  << ",\"checksum\":" << checksum << "}\n";
    } catch (const std::exception &error) {
        std::cerr << "Verilator harness: " << error.what() << '\n';
        return 1;
    }
}
"""


def run(command):
    command = [str(part) for part in command]
    result = subprocess.run(command, cwd=ROOT, text=True, capture_output=True)
    if result.returncode != 0:
        raise RuntimeError(
            f"command failed ({result.returncode}): {shlex.join(command)}\n"
            f"{result.stdout}{result.stderr}"
        )
    return result.stdout.strip()


def timed(command):
    start = time.perf_counter()
    run(command)
    return time.perf_counter() - start


def sv_files(sv_dir, n, variant):
    return [
        sv_dir / f"{module}_N{n}_{variant}.sv"
        for module in (*MODULES, "ooo_mini_ctrl")
    ]


def lint_all(sv_dir):
    linted = []
    for n in SIZES:
        for variant in VARIANTS:
            files = sv_files(sv_dir, n, variant)
            for path in files:
                sources = files if path == files[-1] else [path]
                run(["verilator", "--lint-only", "-Wall", "--top-module", path.stem, *sources])
                linted.append(path.name)
    return linted


def build_verilator(sv_dir, build_dir, n, variant, jobs):
    sources = sv_files(sv_dir, n, variant)
    top = sources[-1].stem
    model = f"V{top}"
    model_dir = build_dir / top
    model_dir.mkdir(parents=True, exist_ok=True)
    harness = model_dir / "main.cpp"
    harness.write_text(
        HARNESS.replace("@MODEL@", model).replace("@N@", str(n))
        .replace("@IDX_W@", str(n.bit_length() - 1)),
        encoding="utf-8",
    )
    # Force a clean generated-model C++ build for repeatable compile times.
    # Verilator's make also compiles its runtime and the harness into this dir.
    obj_dir = model_dir / f"obj_{time.time_ns()}"
    compile_s = timed([
        "verilator", "--cc", "--exe", "--build", "-O3", "-Wall", "--threads", "1",
        "-j", jobs, "--top-module", top, "--Mdir", obj_dir,
        "-CFLAGS", "-O3 -std=c++17", *sources, harness,
    ])
    return obj_dir / model, compile_s


def metrics(command, n, cycles):
    result = json.loads(run(command))
    if result["N"] != n or result["cycles"] != cycles:
        raise RuntimeError(f"unexpected run dimensions: {result}")
    if (type(result["checksum"]) is not int or not 0 <= result["checksum"] < 1 << 64
            or not math.isfinite(result["wall_s"]) or result["wall_s"] <= 0
            or not math.isfinite(result["kips"]) or result["kips"] <= 0):
        raise RuntimeError(f"invalid benchmark metrics: {result}")
    return result


def compare_trace(native_path, verilator_path, cycles, label):
    with native_path.open("rb") as native, verilator_path.open("rb") as verilated:
        count = 0
        for cycle, (a, b) in enumerate(zip_longest(native, verilated)):
            if a != b:
                raise RuntimeError(
                    f"{label} trace mismatch at cycle {cycle}: native={a!r}, Verilator={b!r}"
                )
            if len(a) != 17 or not a.endswith(b"\n"):
                raise RuntimeError(f"{label} malformed trace word at cycle {cycle}: {a!r}")
            count += 1
    if count != cycles:
        raise RuntimeError(f"{label} trace length is {count}, expected {cycles}")


def compare_checksum(a, b, label):
    if a["checksum"] != b["checksum"]:
        raise RuntimeError(f"{label} checksum mismatch: {a['checksum']} vs {b['checksum']}")


def positive_count(text):
    value = int(text)
    if not 0 < value < 1 << 64:
        raise argparse.ArgumentTypeError("expected a positive 64-bit integer")
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out-dir", type=Path, default=ROOT / "out")
    parser.add_argument("--jobs", type=positive_count, default=min(4, os.cpu_count() or 1))
    parser.add_argument("--verify-cycles", type=positive_count, default=200_000)
    parser.add_argument("--bench-cycles", type=positive_count, default=1_000_000)
    args = parser.parse_args()

    out_dir = args.out_dir.resolve()
    ir_dir, sv_dir = out_dir / "ir", out_dir / "sv"
    build_dir = out_dir / "verilator_build"
    build_dir.mkdir(parents=True, exist_ok=True)
    # Each invocation keeps independent raw traces and compilation products.
    run_dir = build_dir / f"run_{time.time_ns()}"
    run_dir.mkdir()
    summary_path = out_dir / "c2ir_verilator_summary.json"
    summary = {
        "status": "running",
        "verify_cycles": args.verify_cycles,
        "bench_cycles": args.bench_cycles,
        "speedup_ratio_definition": "Verilator KIPS / C++ KIPS",
        "build_and_trace_dir": str(run_dir),
        "results": [],
    }
    write_json(summary_path, summary)

    try:
        summary["tools"] = {
            "g++": run(["g++", "--version"]).splitlines()[0],
            "verilator": run(["verilator", "--version"]),
            "clang": run(["/usr/bin/clang", "--version"]).splitlines()[0],
        }
        for script in ("parse_c_to_ir.py", "rewrite_ir.py", "ir_to_sv.py"):
            command = [sys.executable, SCRIPT_DIR / script, "--ir-dir", ir_dir]
            if script == "ir_to_sv.py":
                command += ["--sv-dir", sv_dir]
            run(command)

        summary["linted_sv_files"] = lint_all(sv_dir)
        native = run_dir / "ooo_mini_ctrl"
        summary["gpp_compile_time_s"] = timed([
            "g++", "-O3", "-std=c++17", ROOT / "c_src" / "ooo_mini_ctrl.cpp", "-o", native,
        ])
        summary["native_self_test"] = run([native, "--self-test"])

        for n in BENCH_SIZES:
            reference_verify = None
            reference_speed = None
            for variant in VARIANTS:
                label = f"N{n}_{variant}"
                simulator, compile_s = build_verilator(
                    sv_dir, run_dir, n, variant, args.jobs,
                )
                native_trace = run_dir / f"{label}_native.trace"
                verilator_trace = run_dir / f"{label}_verilator.trace"
                native_base = [native, "--N", n, "--mode", variant, "--cycles"]
                native_verify = metrics(
                    [*native_base, args.verify_cycles, "--dump-all-trace", native_trace],
                    n, args.verify_cycles,
                )
                verilator_verify = metrics(
                    [simulator, args.verify_cycles, verilator_trace], n, args.verify_cycles,
                )
                compare_trace(native_trace, verilator_trace, args.verify_cycles, label)
                compare_checksum(native_verify, verilator_verify, label)

                native_speed = metrics([*native_base, args.bench_cycles], n, args.bench_cycles)
                verilator_speed = metrics(
                    [simulator, args.bench_cycles, "-"], n, args.bench_cycles,
                )
                compare_checksum(native_speed, verilator_speed, label)
                if reference_verify is None:
                    reference_verify = native_verify
                    reference_speed = native_speed
                else:
                    compare_checksum(reference_verify, native_verify, f"N{n} naive vs opt verify")
                    compare_checksum(reference_speed, native_speed, f"N{n} naive vs opt speed")
                    compare_trace(
                        run_dir / f"N{n}_naive_native.trace", native_trace, args.verify_cycles,
                        f"N{n} naive vs opt",
                    )

                summary["results"].append({
                    "N": n,
                    "variant": variant,
                    "verilator_compile_time_s": compile_s,
                    "verify_cycles": args.verify_cycles,
                    "output_mismatches": 0,
                    "checksum_mismatches": 0,
                    "verify_checksum": native_verify["checksum"],
                    "native_trace": native_trace.name,
                    "verilator_trace": verilator_trace.name,
                    "cpp_speed": native_speed,
                    "verilator_speed": verilator_speed,
                    "speedup_ratio": verilator_speed["kips"] / native_speed["kips"],
                })
                write_json(summary_path, summary)
    except (OSError, RuntimeError, ValueError, KeyError) as error:
        summary["status"] = "failed"
        summary["error"] = str(error)
        write_json(summary_path, summary)
        print(f"run_verilator_bench: {error}", file=sys.stderr)
        return 1

    summary["status"] = "pass"
    write_json(summary_path, summary)
    print(summary_path)
    return 0


if __name__ == "__main__":
    sys.exit(main())
