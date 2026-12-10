-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.PolynomialSeeds
public import Stochastic.Randomness.PolynomialAffine
public import Stochastic.Numeric.CounterMean
public import Stochastic.Numeric.InputProfile

@[expose] public section

/-! Native confidence intervals at every prefix of one seeded stream.
Pairwise streams use one entropy word; four-wise streams use two. The source
is decoded once, and the forward sum continues until its data-based stopping
rule or its finite horizon. Numerical preflight precedes all observations.
No population mean or variance is computed by the running algorithm. -/

namespace Stochastic.NativeAnytime

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

abbrev Order := FiniteStitch.Order

def words : Order → Nat
  | .pairwise => 1
  | .fourWise => 2

abbrev Coefficients (order : Order) := PolynomialSeeds.Coefficients (words order)

variable {m : Nat} {input : Fin m → Input.Number}

/-- Count/range checks for all positive prefixes are performed before the
source is observed. The universal count proof is erased from native code. -/
structure Plan (profile : Numeric.InputProfile input) (N : Nat) : Type where
  positive : 0 < N
  field_horizon : N ≤ Seed64.prime
  count_decoding : ∀ i : Fin N, Numeric.rationalValue (i.val+1).toFloat = some ((i.val+1 : Nat) : ℚ)
  overflow_bound : 2 * (N : ℚ) * profile.range ≤ Numeric.IEEE.maxFinite

def Plan.checked (profile : Numeric.InputProfile input) (N : Nat) : Option (Plan profile N) :=
  if hn : 0 < N then
    if hp : N ≤ Seed64.prime then
      if ho : 2*(N : ℚ)*profile.range ≤ Numeric.IEEE.maxFinite then
        if hd : ∀ i : Fin N, Numeric.rationalValue (i.val+1).toFloat = some ((i.val+1 : Nat) : ℚ) then
          some ⟨hn, hp, hd, ho⟩
        else none
      else none
    else none
  else none

def epochCount (N : Nat) : Nat := N.log2+1

theorem epochCount_positive (N : Nat) : 0 < epochCount N := Nat.succ_pos _

theorem before_epochCount (N : Nat) : N < 2^(epochCount N) := by
  rw [epochCount, Nat.log2_eq_log_two]
  exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) N

def Plan.numerical {profile : Numeric.InputProfile input} {N : Nat} (plan : Plan profile N)
    (n : Nat) (hn : 0 < n) (hnN : n ≤ N) : Numeric.IEEE.MeanPlan n where
  positive := hn
  range := profile.range
  range_nonneg := profile.range_nonneg
  conversion := profile.conversion
  conversion_nonneg := profile.conversion_nonneg
  count_decoding := by
    have h := plan.count_decoding ⟨n-1, by omega⟩
    simpa only [Nat.sub_add_cancel hn] using h
  overflow_bound := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnN) (by norm_num : (0 : ℚ) ≤ 2))
    profile.range_nonneg).trans plan.overflow_bound

def statRange (profile : Numeric.InputProfile input) : ℚ :=
  profile.range + profile.conversion + Numeric.IEEE.underflowAllowance

theorem statRange_positive (profile : Numeric.InputProfile input) : 0 < statRange profile := by
  have h : 0 < Numeric.IEEE.underflowAllowance := by
    unfold Numeric.IEEE.underflowAllowance
    positivity
  unfold statRange
  linarith [profile.range_nonneg, profile.conversion_nonneg]

theorem statRange_bound (profile : Numeric.InputProfile input) (i : Fin m) :
    |(input i).rational| ≤ statRange profile := by
  have h : 0 ≤ Numeric.IEEE.underflowAllowance := by
    unfold Numeric.IEEE.underflowAllowance
    positivity
  unfold statRange
  linarith [profile.exact_bound i]

def numericalRadius (profile : Numeric.InputProfile input) (n : Nat) : ℚ :=
  profile.conversion + ((n : ℚ)+1)*Numeric.IEEE.unitRoundoff*profile.range +
    Numeric.IEEE.underflowAllowance

def biasAllowance (profile : Numeric.InputProfile input) : ℚ :=
  2*(m : ℚ)*statRange profile / Seed64.prime

def radius (order : Order) (profile : Numeric.InputProfile input) (D n : Nat) : ℚ :=
  FiniteStitch.radius order (statRange profile) D n + numericalRadius profile n + biasAllowance profile

def estimate (order : Order) (n : Nat) (hnp : n ≤ Seed64.prime)
    (data : Fin Seed64.prime → Numeric.Budget.Value) (seed : Coefficients order) : Float :=
  CounterFold.evaluate MeanOps.floating n hnp (fun i => (data i).floating)
    (PolynomialGenerator.index seed)

structure State where
  count : Nat
  total : Float

def initial : State := ⟨0, 0.0⟩

def step (data : Fin Seed64.prime → Numeric.Budget.Value) (state : State)
    (index : Fin Seed64.prime) : State := ⟨state.count+1, state.total+(data index).floating⟩

def State.mean (state : State) : Float := state.total / state.count.toFloat

inductive Rule where
  | precision (epsilon : ℚ)
  | sign
  | horizon

def done (order : Order) (profile : Numeric.InputProfile input) (D : Nat)
    (rule : Rule) (state : State) : Bool :=
  if state.count = 0 then false else
    match rule with
    | .precision epsilon => decide (radius order profile D state.count ≤ epsilon)
    | .sign => decide (radius order profile D state.count < |Numeric.IEEE.observed state.mean|)
    | .horizon => false

def run (order : Order) {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hm : 0 < m) (D : Nat) (rule : Rule) (seed : Coefficients order) : Stopped State :=
  CounterFold.scan (step (Residue.expand hm profile.values)) (done order profile D rule)
    (PolynomialGenerator.index seed) N 0 (by simpa only [Nat.zero_add] using plan.field_horizon) initial

def seededRun (order : Order) {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hm : 0 < m) (D : Nat) (rule : Rule)
    (source : EntropyVector.Words (words order)) : Option (Stopped State) :=
  (PolynomialSeeds.decode source).map (run order plan hm D rule)

theorem fold_count (data : Fin Seed64.prime → Numeric.Budget.Value)
    (counter : Fin Seed64.prime → Fin Seed64.prime) (n offset : Nat)
    (h : offset+n ≤ Seed64.prime) (state : State) :
    (CounterFold.fold (step data) counter n offset h state).count = state.count+n := by
  induction n generalizing offset state with
  | zero => simp only [CounterFold.fold, Nat.add_zero]
  | succ n ih =>
    simp only [CounterFold.fold, ih, step]
    omega

theorem fold_total (data : Fin Seed64.prime → Numeric.Budget.Value)
    (counter : Fin Seed64.prime → Fin Seed64.prime) (n offset : Nat)
    (h : offset+n ≤ Seed64.prime) (state : State) :
    (CounterFold.fold (step data) counter n offset h state).total =
      CounterFold.fold (fun total i => total+(data i).floating) counter n offset h state.total :=
  CounterFold.fold_hom (step data) (fun total i => total+(data i).floating)
    State.total (fun _ _ => rfl) counter n offset h state

theorem run_steps (order : Order) {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hm : 0 < m) (D : Nat) (rule : Rule) (seed : Coefficients order) :
    (run order plan hm D rule seed).steps ≤ N := CounterFold.scan_steps _ _ _ _ _ _ _

theorem run_prefix (order : Order) {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hm : 0 < m) (D : Nat) (rule : Rule) (seed : Coefficients order) :
    (run order plan hm D rule seed).value.count = (run order plan hm D rule seed).steps ∧
      (run order plan hm D rule seed).steps ≤ N ∧
      (run order plan hm D rule seed).value.mean =
        estimate order (run order plan hm D rule seed).steps
          ((run_steps order plan hm D rule seed).trans plan.field_horizon)
          (Residue.expand hm profile.values) seed := by
  let data : Fin Seed64.prime → Numeric.Budget.Value := Residue.expand hm profile.values
  have hprefix := CounterFold.scan_prefix (step data) (done order profile D rule)
    (PolynomialGenerator.index seed) N 0 (by simpa only [Nat.zero_add] using plan.field_horizon) initial
  have hs := CounterFold.scan_steps (step data) (done order profile D rule)
    (PolynomialGenerator.index seed) N 0 (by simpa only [Nat.zero_add] using plan.field_horizon) initial
  have hc : (run order plan hm D rule seed).value.count = (run order plan hm D rule seed).steps := by
    change State.count ((CounterFold.scan _ _ _ _ _ _ _).value) = _
    rw [hprefix, fold_count]
    simp only [initial, Nat.zero_add, run, data]
  refine ⟨hc, hs, ?_⟩
  unfold State.mean
  rw [hc]
  change State.total ((CounterFold.scan _ _ _ _ _ _ _).value) / _ = _
  rw [hprefix, fold_total]
  rfl

theorem run_halted (order : Order) {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hm : 0 < m) (D : Nat) (rule : Rule) (seed : Coefficients order)
    (h : (run order plan hm D rule seed).halted = true) :
    done order profile D rule (run order plan hm D rule seed).value = true :=
  CounterFold.scan_halted _ _ _ _ _ _ _ h

end Stochastic.NativeAnytime
