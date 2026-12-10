-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.NativeEven

@[expose] public section

/-! Cache the integer-root boundary once per dyadic epoch. The cached execution is proved equal to the specified forward loop, so it inherits the statistical and numerical guarantees. -/

namespace Stochastic.NativeEven

variable {M : Nat} {input : Fin M → Input.Number}

def boundaries (profile : Numeric.InputProfile input) (m D N : Nat) : Nat → ℚ :=
  let values := Vector.ofFn (fun e : Fin (NativeAnytime.epochCount N) =>
    EvenStitch.threshold (NativeAnytime.statRange profile) m D e.val)
  fun epoch => if h : epoch < NativeAnytime.epochCount N then values[epoch]
    else EvenStitch.threshold (NativeAnytime.statRange profile) m D epoch

theorem boundaries_eq (profile : Numeric.InputProfile input) (m D N : Nat) :
    boundaries profile m D N = EvenStitch.threshold (NativeAnytime.statRange profile) m D := by
  funext epoch
  simp only [boundaries,Vector.getElem_ofFn]
  split <;> rfl

def doneWithBoundaries (profile : Numeric.InputProfile input) (thresholds : Nat → ℚ)
    (rule : Rule) (state : State) : Bool :=
  if state.count = 0 then false else
    let r := thresholds state.count.log2/state.count+
      NativeAnytime.numericalRadius profile state.count+biasAllowance profile
    match rule with
    | .precision epsilon => decide (r ≤ epsilon)
    | .sign => decide (r < |Numeric.IEEE.observed state.mean|)
    | .horizon => false

theorem doneWithBoundaries_eq (profile : Numeric.InputProfile input) (m D N : Nat) (rule : Rule) :
    doneWithBoundaries profile (boundaries profile m D N) rule = done profile m D rule := by
  rw [boundaries_eq]
  rfl

def runCached {W : Nat} {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hM : 0 < M) (m D : Nat) (rule : Rule)
    (source : EntropyVector.Words W) : Stopped State :=
  let thresholds := boundaries profile m D N
  CounterFold.scan (step (Residue.expand hM profile.values))
    (doneWithBoundaries profile thresholds rule) (counter source)
    N 0 (by simpa only [Nat.zero_add] using plan.field_horizon) initial

theorem runCached_eq {W : Nat} {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hM : 0 < M) (m D : Nat) (rule : Rule) (source : EntropyVector.Words W) :
    runCached plan hM m D rule source = run plan hM m D rule source := by
  dsimp only [runCached]
  rw [doneWithBoundaries_eq]
  rfl

theorem stopped_cached_bound {W : Nat} {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hM : 0 < M) (m : Nat) (hm : 2 ≤ m) (hmW : m ≤ W)
    (hbudget : W*2 ≤ BinaryGenerator.cardinal) (D : Nat) (hD : 0 < D) (rule : Rule) :
    (EntropyVector.seedProgram W).law.toMeasure.real {source |
      0 < (runCached plan hM m D rule source).value.count ∧
      (radius profile m D (runCached plan hM m D rule source).value.count : ℝ) ≤
        |(Numeric.IEEE.observed (runCached plan hM m D rule source).value.mean : ℝ)-
          (rationalPopulationMean (fun j => (input j).rational) : ℝ)|} ≤
      (NativeAnytime.epochCount N : ℝ)/D := by
  simpa only [runCached_eq] using stopped_native_bound plan hM m hm hmW hbudget D hD rule

theorem scan_steps_positive {p : Nat} {α : Type*} (step : α → Fin p → α)
    (done : α → Bool) (keys : Fin p → Fin p) (n offset : Nat) (hn : 0 < n)
    (h : offset+n ≤ p) (state : α) (hdone : done state = false) :
    0 < (CounterFold.scan step done keys n offset h state).steps := by
  cases n with
  | zero => omega
  | succ n =>
    rw [CounterFold.scan]
    simp only [hdone,Bool.false_eq_true,↓reduceIte,Stopped.advance]
    exact Nat.succ_pos _

theorem run_positive {W : Nat} {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hM : 0 < M) (m D : Nat) (rule : Rule) (source : EntropyVector.Words W) :
    0 < (run plan hM m D rule source).value.count := by
  rw [(run_prefix plan hM m D rule source).1]
  exact scan_steps_positive _ _ _ N 0 plan.positive _ initial rfl

theorem run_finite {W : Nat} {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hM : 0 < M) (m D : Nat) (rule : Rule) (source : EntropyVector.Words W) :
    (run plan hM m D rule source).value.mean.isFinite = true := by
  have hp := run_prefix plan hM m D rule source
  have hnN : (run plan hM m D rule source).value.count ≤ N := by rw [hp.1]; exact hp.2.1
  have h := (numerical_error plan hM _ (run_positive plan hM m D rule source) hnN source).1
  simpa only [hp.1,hp.2.2] using h

theorem run_halted {W : Nat} {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hM : 0 < M) (m D : Nat) (rule : Rule) (source : EntropyVector.Words W)
    (h : (run plan hM m D rule source).halted = true) :
    done profile m D rule (run plan hM m D rule source).value = true :=
  CounterFold.scan_halted _ _ _ _ _ _ _ h

theorem runCached_positive {W : Nat} {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hM : 0 < M) (m D : Nat) (rule : Rule) (source : EntropyVector.Words W) :
    0 < (runCached plan hM m D rule source).value.count := by
  simpa only [runCached_eq] using run_positive plan hM m D rule source

theorem runCached_finite {W : Nat} {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hM : 0 < M) (m D : Nat) (rule : Rule) (source : EntropyVector.Words W) :
    (runCached plan hM m D rule source).value.mean.isFinite = true := by
  simpa only [runCached_eq] using run_finite plan hM m D rule source

theorem cached_coverage {W : Nat} {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hM : 0 < M) (m : Nat) (hm : 2 ≤ m) (hmW : m ≤ W)
    (hbudget : W*2 ≤ BinaryGenerator.cardinal) (D : Nat) (hD : 0 < D) (rule : Rule) :
    (EntropyVector.seedProgram W).law.toMeasure.real {source |
      (radius profile m D (runCached plan hM m D rule source).value.count : ℝ) ≤
        |(Numeric.IEEE.observed (runCached plan hM m D rule source).value.mean : ℝ)-
          (rationalPopulationMean (fun j => (input j).rational) : ℝ)|} ≤
      (NativeAnytime.epochCount N : ℝ)/D := by
  apply (MeasureTheory.measureReal_mono (μ := (EntropyVector.seedProgram W).law.toMeasure)
    (show _ ⊆ {source | 0 < (runCached plan hM m D rule source).value.count ∧
      (radius profile m D (runCached plan hM m D rule source).value.count : ℝ) ≤
        |(Numeric.IEEE.observed (runCached plan hM m D rule source).value.mean : ℝ)-
          (rationalPopulationMean (fun j => (input j).rational) : ℝ)|} from
      fun source h => ⟨runCached_positive plan hM m D rule source,h⟩)).trans
    (stopped_cached_bound plan hM m hm hmW hbudget D hD rule)

end Stochastic.NativeEven
