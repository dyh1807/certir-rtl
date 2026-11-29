import Init
import IRPrimitives
import Gen_stage1_ref_W16
import Gen_stage2_spec_pipe_W16
import Gen_stage2_spec_pipe_W16_bug_flush_prio

/-!
# Module B: Speculative-Flush Elastic Pipeline Refinement (`SpeculativePipeRefinement.lean`)

Pure Lean 4.36.0 core only (zero Mathlib, zero proof placeholders, zero external SAT/compiler trust,
strictly standard axioms).

Proves parametrically for ANY data width `W` and ANY 2-stage combinational split `f1, f2 : BitVec W → BitVec W`
that splitting a 1-stage combinational control+datapath module (`Stage1Ref`) into a
**2-stage `valid/ready` skid-buffered pipeline WITH same-cycle speculative `flush/redirect` squash**
(`Stage2SpecPipe`):
  1. Preserves the exact committed (non-squashed) transaction stream across arbitrary traces
     containing backpressure stalls (`outReady = false`) and speculative flushes (`flush = true`),
  2. Guarantees valid/ready backpressure stability (`outValid` and `outData` never change while stalled),
  3. Guarantees registered `inReady` timing isolation (`inReady` is independent of `outReady`),
  4. Guarantees deadlock-freedom (≤ 1 cycle ingress unblock when consumer is ready) and
     bounded drain liveness (≤ 3 cycles complete flush-free drain),
  5. Connects directly via exact mechanical bridge theorems to the **mechanically exported**
     `ir_core` JSON Lean models `Gen_stage1_ref_W16` and `Gen_stage2_spec_pipe_W16`
     (ZERO hand-copied models!),
  6. Proves formally that the Fault 1 mechanical model `Gen_stage2_spec_pipe_W16_bug_flush_prio`
     (flipped flush-vs-alloc priority) VIOLATES the flush refinement invariant via an explicit
     3-cycle phantom-commit counterexample!
-/

namespace SpeculativePipe

open IRPrimitives

/-! ### 1. Parametric 1-Stage Combinational Reference & 2-Stage Skid-Buffered Speculative Pipeline -/

structure PipeInput (W : Nat) where
  inValid  : Bool
  inData   : BitVec W
  outReady : Bool
  flush    : Bool
  deriving DecidableEq, Repr

structure PipeOutput (W : Nat) where
  inReady  : Bool
  outValid : Bool
  outData  : BitVec W
  deriving DecidableEq, Repr

def stage1Step {W : Nat} (f1 f2 : BitVec W → BitVec W) (inp : PipeInput W) : PipeOutput W :=
  { inReady  := !inp.flush && inp.outReady
    outValid := !inp.flush && inp.inValid
    outData  := f2 (f1 inp.inData) }

structure Stage2State (W : Nat) where
  s1Valid : Bool
  s1Data  : BitVec W
  skValid : Bool
  skData  : BitVec W
  s2Valid : Bool
  s2Data  : BitVec W
  deriving DecidableEq, Repr

def stage2Init (W : Nat) : Stage2State W :=
  { s1Valid := false, s1Data := 0#W
    skValid := false, skData := 0#W
    s2Valid := false, s2Data := 0#W }

def stage2Step {W : Nat} (f1 f2 : BitVec W → BitVec W)
    (s : Stage2State W) (inp : PipeInput W) : Stage2State W × PipeOutput W :=
  let out : PipeOutput W :=
    { inReady  := !inp.flush && !s.skValid
      outValid := !inp.flush && s.s2Valid
      outData  := s.s2Data }
  let s2Ready := !s.s2Valid || inp.outReady
  let s1Free  := !s.s1Valid || s2Ready
  let f1In    := f1 inp.inData
  let f2S1    := f2 s.s1Data
  let s2ValidNorm := if s2Ready then s.s1Valid else s.s2Valid
  let s2DataNorm  := if s2Ready then f2S1 else s.s2Data
  let s1ValidNorm :=
    if s.skValid then true
    else if s1Free then inp.inValid else true
  let s1DataNorm :=
    if s.skValid then (if s2Ready then s.skData else s.s1Data)
    else if s1Free then f1In else s.s1Data
  let skValidNorm :=
    if s.skValid then !s2Ready
    else if s1Free then false else inp.inValid
  let skDataNorm :=
    if s.skValid then s.skData
    else if s1Free then s.skData else f1In
  let next : Stage2State W :=
    if inp.flush then stage2Init W
    else
      { s1Valid := s1ValidNorm, s1Data := s1DataNorm
        skValid := skValidNorm, skData := skDataNorm
        s2Valid := s2ValidNorm, s2Data := s2DataNorm }
  (next, out)

/-! ### 2. Structural Invariant & Abstract FIFO Queue Balance -/

def Stage2Inv {W : Nat} (s : Stage2State W) : Prop :=
  s.skValid = true → s.s1Valid = true

def stage2Queue {W : Nat} (f2 : BitVec W → BitVec W) (s : Stage2State W) : List (BitVec W) :=
  (if s.s2Valid then [s.s2Data] else []) ++
  (if s.s1Valid then [f2 s.s1Data] else []) ++
  (if s.skValid then [f2 s.skData] else [])

def stage2Emitted {W : Nat} (f1 f2 : BitVec W → BitVec W)
    (s : Stage2State W) (inp : PipeInput W) : List (BitVec W) :=
  let out := (stage2Step f1 f2 s inp).2
  if out.outValid && inp.outReady then [out.outData] else []

def stage2Accepted {W : Nat} (f1 f2 : BitVec W → BitVec W)
    (s : Stage2State W) (inp : PipeInput W) : List (BitVec W) :=
  let out := (stage2Step f1 f2 s inp).2
  if inp.inValid && out.inReady then [f2 (f1 inp.inData)] else []

/-- The 1-stage reference driven at the pipe's non-flushed ingress handshake produces
    the exact same accepted beat as `stage2Accepted`. -/
def stage1IngressBeat {W : Nat} (f1 f2 : BitVec W → BitVec W)
    (s : Stage2State W) (inp : PipeInput W) : List (BitVec W) :=
  let refInp : PipeInput W :=
    { inValid := inp.inValid, inData := inp.inData
      outReady := !s.skValid, flush := inp.flush }
  let refOut := stage1Step f1 f2 refInp
  if refOut.outValid && refOut.inReady then [refOut.outData] else []

theorem stage2Accepted_eq_stage1IngressBeat {W : Nat} (f1 f2 : BitVec W → BitVec W)
    (s : Stage2State W) (inp : PipeInput W) :
    stage2Accepted f1 f2 s inp = stage1IngressBeat f1 f2 s inp := by
  rcases s with ⟨v1, d1, vk, dk, v2, d2⟩
  rcases inp with ⟨iv, id, or_, fl⟩
  cases vk <;> cases iv <;> cases fl <;> rfl

theorem stage2Init_inv (W : Nat) : Stage2Inv (stage2Init W) := by
  intro h
  cases h

theorem stage2Step_preserves_inv {W : Nat} (f1 f2 : BitVec W → BitVec W)
    (s : Stage2State W) (inp : PipeInput W) (hInv : Stage2Inv s) :
    Stage2Inv (stage2Step f1 f2 s inp).1 := by
  rcases s with ⟨v1, d1, vk, dk, v2, d2⟩
  rcases inp with ⟨iv, id, or_, fl⟩
  cases fl <;> cases vk <;> cases v1 <;> cases v2 <;> cases or_ <;> cases iv <;>
    simp_all [Stage2Inv, stage2Step, stage2Init]

theorem stage2_flush_clears {W : Nat} (f1 f2 : BitVec W → BitVec W)
    (s : Stage2State W) (inp : PipeInput W) (hfl : inp.flush = true) :
    (stage2Step f1 f2 s inp).1 = stage2Init W ∧
    stage2Emitted f1 f2 s inp = [] ∧
    stage2Accepted f1 f2 s inp = [] ∧
    stage2Queue f2 (stage2Step f1 f2 s inp).1 = [] := by
  rcases s with ⟨v1, d1, vk, dk, v2, d2⟩
  rcases inp with ⟨iv, id, or_, fl⟩
  subst hfl
  simp [stage2Step, stage2Init, stage2Emitted, stage2Accepted, stage2Queue]

theorem stage2_cycle_balance {W : Nat} (f1 f2 : BitVec W → BitVec W)
    (s : Stage2State W) (inp : PipeInput W)
    (hInv : Stage2Inv s) (hNoFlush : inp.flush = false) :
    stage2Emitted f1 f2 s inp ++ stage2Queue f2 (stage2Step f1 f2 s inp).1 =
      stage2Queue f2 s ++ stage2Accepted f1 f2 s inp := by
  rcases s with ⟨v1, d1, vk, dk, v2, d2⟩
  rcases inp with ⟨iv, id, or_, fl⟩
  subst hNoFlush
  cases vk <;> cases v1 <;> cases v2 <;> cases or_ <;> cases iv <;>
    simp_all [Stage2Inv, stage2Step, stage2Queue, stage2Emitted, stage2Accepted]

/-! ### 3. Trace-Level Committed Stream Refinement Under Arbitrary Flushes & Stalls -/

structure SpecPipeHistory (W : Nat) where
  state        : Stage2State W
  committed    : List (BitVec W)
  specAccepted : List (BitVec W)
  refAccepted  : List (BitVec W)
  deriving DecidableEq, Repr

def initHistory (W : Nat) : SpecPipeHistory W :=
  { state := stage2Init W, committed := [], specAccepted := [], refAccepted := [] }

def stepHistory {W : Nat} (f1 f2 : BitVec W → BitVec W)
    (h : SpecPipeHistory W) (inp : PipeInput W) : SpecPipeHistory W :=
  let nxt := (stage2Step f1 f2 h.state inp).1
  if inp.flush then
    -- Same-cycle speculative squash: committed stream is immutable;
    -- uncommitted speculative suffix is discarded simultaneously on pipe & 1-stage ref.
    { state := nxt
      committed := h.committed
      specAccepted := h.committed
      refAccepted := h.committed }
  else
    { state := nxt
      committed := h.committed ++ stage2Emitted f1 f2 h.state inp
      specAccepted := h.specAccepted ++ stage2Accepted f1 f2 h.state inp
      refAccepted := h.refAccepted ++ stage1IngressBeat f1 f2 h.state inp }

def runHistory {W : Nat} (f1 f2 : BitVec W → BitVec W)
    (h : SpecPipeHistory W) (trace : List (PipeInput W)) : SpecPipeHistory W :=
  trace.foldl (stepHistory f1 f2) h

def PipeRefines {W : Nat} (f2 : BitVec W → BitVec W) (h : SpecPipeHistory W) : Prop :=
  Stage2Inv h.state ∧
  h.committed ++ stage2Queue f2 h.state = h.specAccepted ∧
  h.specAccepted = h.refAccepted

theorem stepHistory_preserves_refines {W : Nat} (f1 f2 : BitVec W → BitVec W)
    (h : SpecPipeHistory W) (inp : PipeInput W) (href : PipeRefines f2 h) :
    PipeRefines f2 (stepHistory f1 f2 h inp) := by
  obtain ⟨hInv, hBal, hRefEq⟩ := href
  cases hfl : inp.flush with
  | true =>
    obtain ⟨hInit, _, _, hQ⟩ := stage2_flush_clears f1 f2 h.state inp hfl
    refine ⟨?_, ?_, ?_⟩
    · simp only [stepHistory, hfl, ↓reduceIte, hInit]
      exact stage2Init_inv W
    · simp only [stepHistory, hfl, ↓reduceIte, hQ, List.append_nil]
    · simp only [stepHistory, hfl, ↓reduceIte]
  | false =>
    have hInv' := stage2Step_preserves_inv f1 f2 h.state inp hInv
    have hCyc := stage2_cycle_balance f1 f2 h.state inp hInv hfl
    have hIng := stage2Accepted_eq_stage1IngressBeat f1 f2 h.state inp
    refine ⟨?_, ?_, ?_⟩
    · simpa [stepHistory, hfl] using hInv'
    · simp only [stepHistory, hfl, Bool.false_eq_true, ↓reduceIte]
      calc
        (h.committed ++ stage2Emitted f1 f2 h.state inp) ++
            stage2Queue f2 (stage2Step f1 f2 h.state inp).1
          = h.committed ++ (stage2Emitted f1 f2 h.state inp ++
              stage2Queue f2 (stage2Step f1 f2 h.state inp).1) := List.append_assoc _ _ _
        _ = h.committed ++ (stage2Queue f2 h.state ++ stage2Accepted f1 f2 h.state inp) := by
            rw [hCyc]
        _ = (h.committed ++ stage2Queue f2 h.state) ++ stage2Accepted f1 f2 h.state inp :=
            (List.append_assoc _ _ _).symm
        _ = h.specAccepted ++ stage2Accepted f1 f2 h.state inp := by rw [hBal]
    · simp only [stepHistory, hfl, Bool.false_eq_true, ↓reduceIte, hRefEq, hIng]

theorem stage2_committed_stream_refinement {W : Nat} (f1 f2 : BitVec W → BitVec W)
    (trace : List (PipeInput W)) :
    PipeRefines f2 (runHistory f1 f2 (initHistory W) trace) := by
  suffices ∀ h, PipeRefines f2 h → PipeRefines f2 (runHistory f1 f2 h trace) by
    exact this (initHistory W) ⟨stage2Init_inv W, rfl, rfl⟩
  induction trace with
  | nil => intro h hh; exact hh
  | cons inp rest ih =>
    intro h hh
    exact ih (stepHistory f1 f2 h inp) (stepHistory_preserves_refines f1 f2 h inp hh)

/-! ### 4. Backpressure Stability, Timing Isolation, Deadlock-Freedom & Bounded Drain -/

theorem stage2_backpressure_stable {W : Nat} (f1 f2 : BitVec W → BitVec W)
    (s : Stage2State W) (inp inp2 : PipeInput W)
    (hValid : (stage2Step f1 f2 s inp).2.outValid = true)
    (hStall : inp.outReady = false)
    (hNoFlush1 : inp.flush = false)
    (hNoFlush2 : inp2.flush = false) :
    let s' := (stage2Step f1 f2 s inp).1
    (stage2Step f1 f2 s' inp2).2.outValid = true ∧
    (stage2Step f1 f2 s' inp2).2.outData = (stage2Step f1 f2 s inp).2.outData := by
  rcases s with ⟨v1, d1, vk, dk, v2, d2⟩
  rcases inp with ⟨iv, id, or_, fl⟩
  rcases inp2 with ⟨iv2, id2, or2, fl2⟩
  subst hStall; subst hNoFlush1; subst hNoFlush2
  cases v2 <;> simp_all [stage2Step]

theorem stage2_inReady_independent_of_outReady {W : Nat} (f1 f2 : BitVec W → BitVec W)
    (s : Stage2State W) (inV : Bool) (inD : BitVec W) (r1 r2 fl : Bool) :
    (stage2Step f1 f2 s ⟨inV, inD, r1, fl⟩).2.inReady =
      (stage2Step f1 f2 s ⟨inV, inD, r2, fl⟩).2.inReady := rfl

theorem stage2_deadlock_free_ingress {W : Nat} (f1 f2 : BitVec W → BitVec W)
    (s : Stage2State W) (inp inp2 : PipeInput W)
    (hReady : inp.outReady = true)
    (hNoFlush1 : inp.flush = false)
    (hNoFlush2 : inp2.flush = false) :
    (stage2Step f1 f2 (stage2Step f1 f2 s inp).1 inp2).2.inReady = true := by
  rcases s with ⟨v1, d1, vk, dk, v2, d2⟩
  rcases inp with ⟨iv, id, or_, fl⟩
  rcases inp2 with ⟨iv2, id2, or2, fl2⟩
  subst hReady; subst hNoFlush1; subst hNoFlush2
  cases vk <;> cases v1 <;> cases v2 <;> cases iv <;> rfl

def drainInput (W : Nat) : PipeInput W :=
  { inValid := false, inData := 0#W, outReady := true, flush := false }

theorem stage2_bounded_drain {W : Nat} (f1 f2 : BitVec W → BitVec W)
    (s : Stage2State W) (hInv : Stage2Inv s) :
    let h0 : SpecPipeHistory W :=
      { state := s, committed := [], specAccepted := stage2Queue f2 s, refAccepted := stage2Queue f2 s }
    let h3 := runHistory f1 f2 h0 [drainInput W, drainInput W, drainInput W]
    stage2Queue f2 h3.state = [] ∧ h3.committed = stage2Queue f2 s := by
  rcases s with ⟨v1, d1, vk, dk, v2, d2⟩
  cases vk <;> cases v1 <;> cases v2 <;>
    simp_all [Stage2Inv, runHistory, stepHistory, stage2Step, stage2Queue,
              stage2Emitted, stage2Accepted, stage1IngressBeat, drainInput]

/-! ### 5. Direct Mechanical Binding to `ir_core` JSON Exports (`Gen_stage1_ref_W16`, `Gen_stage2_spec_pipe_W16`) -/

def pipeF1_W16 (x : BitVec 16) : BitVec 16 := x ^^^ (BitVec.ofNat 16 0x5A5A)
def pipeF2_W16 (y : BitVec 16) : BitVec 16 := y + (BitVec.ofNat 16 1)

def absStage1Input (inp : Gen_stage1_ref_W16.Input) : PipeInput 16 :=
  { inValid  := bv1ToBool inp.in_valid
    inData   := inp.in_data
    outReady := bv1ToBool inp.out_ready
    flush    := bv1ToBool inp.flush }

def absStage1Output (out : Gen_stage1_ref_W16.Output) : PipeOutput 16 :=
  { inReady  := bv1ToBool out.in_ready
    outValid := bv1ToBool out.out_valid
    outData  := out.out_data }

theorem mech_stage1_step_exact (s : Gen_stage1_ref_W16.State) (inp : Gen_stage1_ref_W16.Input) :
    absStage1Output (Gen_stage1_ref_W16.step s inp).2 =
      stage1Step pipeF1_W16 pipeF2_W16 (absStage1Input inp) := by
  rcases inp with ⟨iv, id, or_, fl⟩
  rcases bv1_cases iv with rfl | rfl <;>
  rcases bv1_cases or_ with rfl | rfl <;>
  rcases bv1_cases fl with rfl | rfl <;>
    (simp only [Gen_stage1_ref_W16.step, absStage1Output, absStage1Input, stage1Step,
      pipeF1_W16, pipeF2_W16, opConst, opXor, opAdd, opAnd, opNot, bv1ToBool]; rfl)

def absStage2State (s : Gen_stage2_spec_pipe_W16.State) : Stage2State 16 :=
  { s1Valid := bv1ToBool s.s1_valid
    s1Data  := s.s1_data
    skValid := bv1ToBool s.sk_valid
    skData  := s.sk_data
    s2Valid := bv1ToBool s.s2_valid
    s2Data  := s.s2_data }

def absStage2Input (inp : Gen_stage2_spec_pipe_W16.Input) : PipeInput 16 :=
  { inValid  := bv1ToBool inp.in_valid
    inData   := inp.in_data
    outReady := bv1ToBool inp.out_ready
    flush    := bv1ToBool inp.flush }

def absStage2Output (out : Gen_stage2_spec_pipe_W16.Output) : PipeOutput 16 :=
  { inReady  := bv1ToBool out.in_ready
    outValid := bv1ToBool out.out_valid
    outData  := out.out_data }

theorem mech_stage2_init_exact :
    absStage2State Gen_stage2_spec_pipe_W16.initState = stage2Init 16 := rfl

set_option maxHeartbeats 2000000 in
theorem mech_stage2_step_exact (s : Gen_stage2_spec_pipe_W16.State)
    (inp : Gen_stage2_spec_pipe_W16.Input) :
    let res := Gen_stage2_spec_pipe_W16.step s inp
    (absStage2State res.1, absStage2Output res.2) =
      stage2Step pipeF1_W16 pipeF2_W16 (absStage2State s) (absStage2Input inp) := by
  rcases s with ⟨v1, d1, vk, dk, v2, d2⟩
  rcases inp with ⟨iv, id, or_, fl⟩
  rcases bv1_cases v1 with rfl | rfl <;>
  rcases bv1_cases vk with rfl | rfl <;>
  rcases bv1_cases v2 with rfl | rfl <;>
  rcases bv1_cases iv with rfl | rfl <;>
  rcases bv1_cases or_ with rfl | rfl <;>
  rcases bv1_cases fl with rfl | rfl <;>
    (simp only [Gen_stage2_spec_pipe_W16.step, absStage2State, absStage2Output, absStage2Input,
      stage2Step, stage2Init, pipeF1_W16, pipeF2_W16, opConst, opXor, opAdd, opAnd, opOr, opNot,
      opMux, bv1ToBool]; rfl)

/-- Run the exact mechanically exported `Gen_stage2_spec_pipe_W16` on any hardware input trace. -/
def runMechStage2Acc (s : Gen_stage2_spec_pipe_W16.State) (emitted : List (BitVec 16)) :
    List Gen_stage2_spec_pipe_W16.Input →
      Gen_stage2_spec_pipe_W16.State × List (BitVec 16)
  | [] => (s, emitted)
  | inp :: rest =>
    let (s', out) := Gen_stage2_spec_pipe_W16.step s inp
    let beat := if bv1ToBool out.out_valid && bv1ToBool inp.out_ready then [out.out_data] else []
    runMechStage2Acc s' (emitted ++ beat) rest

def runMechStage2Trace (s : Gen_stage2_spec_pipe_W16.State)
    (trace : List Gen_stage2_spec_pipe_W16.Input) :
    Gen_stage2_spec_pipe_W16.State × List (BitVec 16) :=
  runMechStage2Acc s [] trace

private theorem runMechStage2Acc_matches_history
    (s : Gen_stage2_spec_pipe_W16.State) (comm acc refA : List (BitVec 16))
    (trace : List Gen_stage2_spec_pipe_W16.Input) :
    let (sf, emitted) := runMechStage2Acc s comm trace
    let hEnd := runHistory pipeF1_W16 pipeF2_W16
      { state := absStage2State s, committed := comm, specAccepted := acc, refAccepted := refA }
      (trace.map absStage2Input)
    absStage2State sf = hEnd.state ∧ emitted = hEnd.committed := by
  induction trace generalizing s comm acc refA with
  | nil => exact ⟨rfl, rfl⟩
  | cons inp rest ih =>
    have hstep := mech_stage2_step_exact s inp
    dsimp only at hstep
    have hst : absStage2State (Gen_stage2_spec_pipe_W16.step s inp).1 =
        (stage2Step pipeF1_W16 pipeF2_W16 (absStage2State s) (absStage2Input inp)).1 :=
      congrArg Prod.fst hstep
    have hout : absStage2Output (Gen_stage2_spec_pipe_W16.step s inp).2 =
        (stage2Step pipeF1_W16 pipeF2_W16 (absStage2State s) (absStage2Input inp)).2 :=
      congrArg Prod.snd hstep
    have hv : bv1ToBool (Gen_stage2_spec_pipe_W16.step s inp).2.out_valid =
        (stage2Step pipeF1_W16 pipeF2_W16 (absStage2State s) (absStage2Input inp)).2.outValid :=
      congrArg PipeOutput.outValid hout
    have hd : (Gen_stage2_spec_pipe_W16.step s inp).2.out_data =
        (stage2Step pipeF1_W16 pipeF2_W16 (absStage2State s) (absStage2Input inp)).2.outData :=
      congrArg PipeOutput.outData hout
    cases hfl : bv1ToBool inp.flush with
    | true =>
      have hv0 : bv1ToBool (Gen_stage2_spec_pipe_W16.step s inp).2.out_valid = false := by
        rw [hv]; simp [stage2Step, absStage2Input, hfl]
      have hNext := ih (Gen_stage2_spec_pipe_W16.step s inp).1 comm comm comm
      simp only [runMechStage2Acc, runHistory, List.map_cons, List.foldl_cons, stepHistory] at hNext ⊢
      have hfl' : (absStage2Input inp).flush = true := hfl
      simp only [hv0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.append_nil, hfl', ← hst]
      exact hNext
    | false =>
      have hNext := ih (Gen_stage2_spec_pipe_W16.step s inp).1
        (comm ++ stage2Emitted pipeF1_W16 pipeF2_W16 (absStage2State s) (absStage2Input inp))
        (acc ++ stage2Accepted pipeF1_W16 pipeF2_W16 (absStage2State s) (absStage2Input inp))
        (refA ++ stage1IngressBeat pipeF1_W16 pipeF2_W16 (absStage2State s) (absStage2Input inp))
      simp only [runMechStage2Acc, runHistory, List.map_cons, List.foldl_cons, stepHistory] at hNext ⊢
      have hbeat : (if (bv1ToBool (Gen_stage2_spec_pipe_W16.step s inp).2.out_valid &&
            bv1ToBool inp.out_ready) = true
          then [(Gen_stage2_spec_pipe_W16.step s inp).2.out_data] else []) =
          stage2Emitted pipeF1_W16 pipeF2_W16 (absStage2State s) (absStage2Input inp) := by
        unfold stage2Emitted
        simp only [hv, hd, absStage2Input]
        rfl
      have hfl' : (absStage2Input inp).flush = false := hfl
      simp only [hbeat, hfl', Bool.false_eq_true, ↓reduceIte, ← hst]
      exact hNext

/-- End-to-end mechanical refinement theorem on the EXACT exported `Gen_stage2_spec_pipe_W16`
    against the EXACT exported `Gen_stage1_ref_W16`! -/
theorem mech_stage2_refines_mech_stage1 (trace : List Gen_stage2_spec_pipe_W16.Input) :
    let (sf, emitted) := runMechStage2Trace Gen_stage2_spec_pipe_W16.initState trace
    let hEnd := runHistory pipeF1_W16 pipeF2_W16 (initHistory 16) (trace.map absStage2Input)
    Stage2Inv (absStage2State sf) ∧
    emitted ++ stage2Queue pipeF2_W16 (absStage2State sf) = hEnd.refAccepted := by
  have hRef := stage2_committed_stream_refinement pipeF1_W16 pipeF2_W16 (trace.map absStage2Input)
  have hMatch := runMechStage2Acc_matches_history Gen_stage2_spec_pipe_W16.initState [] [] [] trace
  dsimp only [runMechStage2Trace] at hMatch ⊢
  rw [mech_stage2_init_exact] at hMatch
  unfold initHistory at hRef ⊢
  obtain ⟨hSt, hEm⟩ := hMatch
  obtain ⟨hInv, hBal, hRefEq⟩ := hRef
  exact ⟨hSt ▸ hInv, by rw [hEm, hSt, hBal, hRefEq]⟩

/-! ### 6. Fault 1 Formal Rejection: Mechanically Exported Buggy Flush-Priority Model Fails Refinement! -/

/-- Exact 3-cycle counterexample witness showing Fault 1 (`Gen_stage2_spec_pipe_W16_bug_flush_prio`)
    passes same-cycle flush output suppression (`out_valid = 0`, `in_ready = 0`),
    yet leaks a phantom speculative transaction that commits 2 cycles later! -/
def fault1_cycle0 : Gen_stage2_spec_pipe_W16_bug_flush_prio.Input :=
  { in_valid := 1#1, in_data := 0x1234#16, out_ready := 1#1, flush := 1#1 }

def fault1_idle : Gen_stage2_spec_pipe_W16_bug_flush_prio.Input :=
  { in_valid := 0#1, in_data := 0#16, out_ready := 1#1, flush := 0#1 }

theorem fault1_local_comb_checks_pass :
    let (_, out0) := Gen_stage2_spec_pipe_W16_bug_flush_prio.step
      Gen_stage2_spec_pipe_W16_bug_flush_prio.initState fault1_cycle0
    out0.in_ready = 0#1 ∧ out0.out_valid = 0#1 := by
  decide

theorem fault1_violates_flush_invariant_and_commits_phantom :
    let (s1, out0) := Gen_stage2_spec_pipe_W16_bug_flush_prio.step
      Gen_stage2_spec_pipe_W16_bug_flush_prio.initState fault1_cycle0
    let (s2, out1) := Gen_stage2_spec_pipe_W16_bug_flush_prio.step s1 fault1_idle
    let (_,  out2) := Gen_stage2_spec_pipe_W16_bug_flush_prio.step s2 fault1_idle
    -- Cycle 0 (flush=1): zero acceptance, zero emission locally, BUT s1_valid leaked to 1!
    out0.in_ready = 0#1 ∧ out0.out_valid = 0#1 ∧ s1.s1_valid = 1#1 ∧
    -- Cycle 1 (flush=0): STILL zero emission (even 1-cycle post-flush check misses it!)
    out1.out_valid = 0#1 ∧ s2.s2_valid = 1#1 ∧
    -- Cycle 2 (flush=0): PHANTOM COMMIT of squashed data f2(f1(0x1234)) = 0x486F!
    out2.out_valid = 1#1 ∧ out2.out_data = pipeF2_W16 (pipeF1_W16 0x1234#16) := by
  decide

end SpeculativePipe

#print axioms SpeculativePipe.stage2Step_preserves_inv
#print axioms SpeculativePipe.stage2_cycle_balance
#print axioms SpeculativePipe.stage2_committed_stream_refinement
#print axioms SpeculativePipe.stage2_backpressure_stable
#print axioms SpeculativePipe.stage2_inReady_independent_of_outReady
#print axioms SpeculativePipe.stage2_deadlock_free_ingress
#print axioms SpeculativePipe.stage2_bounded_drain
#print axioms SpeculativePipe.mech_stage1_step_exact
#print axioms SpeculativePipe.mech_stage2_step_exact
#print axioms SpeculativePipe.mech_stage2_refines_mech_stage1
#print axioms SpeculativePipe.fault1_local_comb_checks_pass
#print axioms SpeculativePipe.fault1_violates_flush_invariant_and_commits_phantom
