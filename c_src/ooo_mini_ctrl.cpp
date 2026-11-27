#include "iq_priority_select.hpp"
#include "rename_freelist_prefix.hpp"

#include <charconv>
#include <chrono>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <string>
#include <string_view>

namespace {

constexpr uint64_t trace_seed = 0x123456789ABCDEFULL;
constexpr uint64_t checksum_seed = 14695981039346656037ULL;
constexpr uint64_t checksum_multiplier = 1099511628211ULL;
constexpr uint64_t short_trace_limit = 256;

template<int N>
struct State {
    bool iq_valid_q[N]{};
    bool iq_ready_q[N]{};
    bool fl_free_q[N]{};
    uint64_t rng_q = trace_seed;
};

struct Outputs {
    bool grant_valid = false;
    uint32_t grant_idx = 0;
    uint32_t free_count = 0;
    bool alloc_ok[4]{};
    uint32_t alloc_idx[4]{};
};

uint64_t xorshift64(uint64_t value) {
    value ^= value << 13;
    value ^= value >> 7;
    value ^= value << 17;
    return value;
}

template<int N, bool Optimized>
Outputs evaluate(const State<N> &cur) {
    bool req_valid[4];
    for (int k = 0; k < 4; k++) {
        req_valid[k] = ((cur.rng_q >> k) & 1) != 0;
    }

    Outputs out;
    if constexpr (Optimized) {
        iq_select_tree<N>(cur.iq_valid_q, cur.iq_ready_q, out.grant_valid, out.grant_idx);
        freelist_alloc_tree<N>(cur.fl_free_q, req_valid, out.free_count,
                               out.alloc_ok, out.alloc_idx);
    } else {
        iq_select_naive<N>(cur.iq_valid_q, cur.iq_ready_q, out.grant_valid, out.grant_idx);
        freelist_alloc_naive<N>(cur.fl_free_q, req_valid, out.free_count,
                                out.alloc_ok, out.alloc_idx);
    }
    return out;
}

template<int N>
void step(const State<N> &cur, State<N> &next) {
    const uint64_t valid = xorshift64(cur.rng_q);
    const uint64_t ready = xorshift64(valid);
    const uint64_t free_mask = xorshift64(ready);
    next.rng_q = xorshift64(free_mask);
    for (int i = 0; i < N; i++) {
        next.iq_valid_q[i] = ((valid >> i) & 1) != 0;
        next.iq_ready_q[i] = ((ready >> i) & 1) != 0;
        next.fl_free_q[i] = ((free_mask >> i) & 1) != 0;
    }
}

// One fixed-width trace word for every supported N. Bit 0 is grant_valid,
// 6:1 is grant_idx, 13:7 is free_count, 17:14 is alloc_ok, and each six-bit
// alloc_idx[k] starts at bit 18 + 6*k. The upper bits are zero.
uint64_t trace_word(const Outputs &out) {
    uint64_t word = uint64_t(out.grant_valid) |
                    (uint64_t(out.grant_idx) << 1) |
                    (uint64_t(out.free_count) << 7);
    for (int k = 0; k < 4; k++) {
        word |= uint64_t(out.alloc_ok[k]) << (14 + k);
        word |= uint64_t(out.alloc_idx[k]) << (18 + 6 * k);
    }
    return word;
}

bool equal(const Outputs &a, const Outputs &b) {
    if (a.grant_valid != b.grant_valid || a.grant_idx != b.grant_idx ||
        a.free_count != b.free_count) {
        return false;
    }
    for (int k = 0; k < 4; k++) {
        if (a.alloc_ok[k] != b.alloc_ok[k] || a.alloc_idx[k] != b.alloc_idx[k]) {
            return false;
        }
    }
    return true;
}

template<int N>
void self_test() {
    State<N> cur;
    State<N> next;
    for (uint64_t cycle = 0; cycle < 10000; cycle++) {
        if (!equal(evaluate<N, false>(cur), evaluate<N, true>(cur))) {
            throw std::runtime_error("self-test mismatch at N=" + std::to_string(N) +
                                     ", cycle=" + std::to_string(cycle));
        }
        step(cur, next);
        cur = next;
    }
}

struct Options {
    int n = 32;
    uint64_t cycles = 1000000;
    bool optimized = false;
    bool self_test = false;
    bool dump_all = false;
    std::string trace_path;
};

uint64_t parse_number(std::string_view text) {
    uint64_t result = 0;
    const auto parsed = std::from_chars(text.data(), text.data() + text.size(), result);
    if (parsed.ec != std::errc{} || parsed.ptr != text.data() + text.size()) {
        throw std::runtime_error("invalid integer: " + std::string(text));
    }
    return result;
}

Options parse_options(int argc, char **argv) {
    Options options;
    for (int i = 1; i < argc; i++) {
        const std::string_view name(argv[i]);
        if (name == "--self-test") {
            options.self_test = true;
            continue;
        }
        if (name != "--N" && name != "--cycles" && name != "--mode" &&
            name != "--dump-trace" && name != "--dump-all-trace") {
            throw std::runtime_error("unknown option: " + std::string(name));
        }
        if (++i == argc) {
            throw std::runtime_error("missing value for " + std::string(name));
        }
        const std::string_view value(argv[i]);
        if (name == "--N") {
            const auto n = parse_number(value);
            if (n != 8 && n != 16 && n != 32 && n != 64) {
                throw std::runtime_error("--N must be 8, 16, 32, or 64");
            }
            options.n = static_cast<int>(n);
        } else if (name == "--cycles") {
            options.cycles = parse_number(value);
            if (options.cycles == 0) {
                throw std::runtime_error("--cycles must be positive");
            }
        } else if (name == "--mode") {
            if (value != "naive" && value != "opt") {
                throw std::runtime_error("--mode must be naive or opt");
            }
            options.optimized = value == "opt";
        } else {
            if (value.empty() || !options.trace_path.empty()) {
                throw std::runtime_error("specify exactly one nonempty trace path");
            }
            options.trace_path = value;
            options.dump_all = name == "--dump-all-trace";
        }
    }
    return options;
}

template<int N, bool Optimized>
void benchmark(const Options &options) {
    std::ofstream trace;
    uint64_t dump_cycles = 0;
    if (!options.trace_path.empty()) {
        trace.open(options.trace_path, std::ios::binary);
        if (!trace) {
            throw std::runtime_error("cannot open trace: " + options.trace_path);
        }
        trace << std::hex << std::setfill('0');
        dump_cycles = options.dump_all || options.cycles < short_trace_limit
                        ? options.cycles : short_trace_limit;
    }

    State<N> cur;
    State<N> next;
    uint64_t checksum = checksum_seed;
    const auto start = std::chrono::steady_clock::now();
    for (uint64_t cycle = 0; cycle < options.cycles; cycle++) {
        // Cycle zero observes reset state. The update takes effect in the
        // following cycle, matching the rising edge of the SV wrapper.
        const uint64_t word = trace_word(evaluate<N, Optimized>(cur));
        checksum = (checksum ^ word) * checksum_multiplier;
        if (cycle < dump_cycles) {
            trace << std::setw(16) << word << '\n';
        }
        step(cur, next);
        cur = next;
    }
    const double wall_s =
        std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();

    if (dump_cycles != 0) {
        trace.close();
        if (!trace) {
            throw std::runtime_error("cannot write trace: " + options.trace_path);
        }
    }

    const double kips = wall_s > 0 ? static_cast<double>(options.cycles) / wall_s / 1000 : 0;
    std::cout << std::setprecision(17)
              << "{\"N\":" << N << ",\"cycles\":" << options.cycles
              << ",\"wall_s\":" << wall_s << ",\"kips\":" << kips
              << ",\"checksum\":" << checksum << "}\n";
}

template<int N>
void dispatch(const Options &options) {
    if (options.optimized) {
        benchmark<N, true>(options);
    } else {
        benchmark<N, false>(options);
    }
}

}  // namespace

int main(int argc, char **argv) {
    try {
        const Options options = parse_options(argc, argv);
        if (options.self_test) {
            self_test<8>();
            self_test<16>();
            self_test<32>();
            self_test<64>();
            std::cout << "PASS: naive and opt matched all outputs for 10000 cycles at each N\n";
            return 0;
        }
        switch (options.n) {
        case 8:  dispatch<8>(options); break;
        case 16: dispatch<16>(options); break;
        case 32: dispatch<32>(options); break;
        case 64: dispatch<64>(options); break;
        }
        return 0;
    } catch (const std::exception &error) {
        std::cerr << "ooo_mini_ctrl: " << error.what() << '\n';
        return 1;
    }
}
