-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Research.LimitedTesting
public import Stochastic.Research.LimitedTestingMaximal
public import Stochastic.Randomness.PolynomialProcess
public import Stochastic.Randomness.PolynomialSeeds
public import Stochastic.Randomness.SourceNecessity
public import Stochastic.Randomness.CounterFold

@[expose] public section

namespace StochasticTests.LimitedResearch

open Stochastic MeasureTheory ProbabilityTheory LimitedTesting
open scoped BigOperators

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The forcing construction must cover ties at the null mean, not just
histories whose observations differ from that mean. -/
noncomputable def tiedAtom : MeanAtom (p := 5) (1/2) (1/2) :=
  meanAtom (1/2) (1/2) (by norm_num) (by decide) (by norm_num) (by norm_num)

example : tiedAtom.value 0 = 1/2 := tiedAtom.at_zero
example : (∑ i, tiedAtom.value i) = 5/2 := by
  simpa only [Nat.cast_ofNat, mul_one_div] using tiedAtom.mean_sum
example (i : Fin 5) (hi : i ≠ 0) : tiedAtom.value i ≠ 1/2 :=
  fun h => hi (tiedAtom.only_zero i h)

example (a : ℝ) (ha : a = 0 ∨ a = 1) :
    ∃ atom : MeanAtom (p := 5) (1/2) a, atom.value 0 = a ∧
      (∑ i, atom.value i) = 5/2 := by
  have ha' : a ∈ Set.Icc (0 : ℝ) 1 := by rcases ha with rfl | rfl <;> norm_num
  let atom := meanAtom (p := 5) (1/2) a ha' (by decide) (by norm_num) (by norm_num)
  exact ⟨atom, atom.at_zero, by simpa only [Nat.cast_ofNat, mul_one_div] using atom.mean_sum⟩

example (M : ∀ n, (Fin n → ℝ) → ℝ)
    (valid : ∀ P, MeanOnlyNull 1 (1/2) P →
      Supermartingale (canonicalProcess M) Tape.history P)
    (x y : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    M 2 (Fin.snoc (fun _ : Fin 1 => x) y) ≤ M 1 (fun _ => x) :=
  no_later_increase 1 (by decide) (1/2) (by norm_num) (by norm_num)
    M valid 1 (by decide) (fun _ => x) (fun _ => hx) y hy

example {P : Measure (Nat → ℝ)} (hP : MeanOnlyNull 2 (1/2) P) :
    Martingale (firstStepBet (1/2) 2) Tape.history P := firstStepBet_martingale hP 2

example {P : Measure (Nat → ℝ)} (hP : MeanOnlyNull 2 (1/2) P) (n : Nat) :
    0 ≤ᵐ[P] firstStepBet (1/2) 2 n :=
  firstStepBet_nonnegative hP (by norm_num) 2 (by norm_num) (by norm_num) n

example : 1 < ∫ omega, firstStepBet (1/2) 2 1 omega
    ∂Measure.dirac (fun _ : Nat => (3/4 : ℝ)) :=
  firstStepBet_alternative_power (1/2) (3/4) 2 (by norm_num) (by norm_num)

/-- A zero-variance law must remain valid for every horizon, including zero. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    LimitedMaximal.CenteredFourWise (fun (_ : Nat) (_ : Ω) => (0 : ℝ)) P where
  independent := LimitedIndependent.constant (fun _ => 0) 4
  square_integrable := fun _ => memLp_const 0
  centered := fun _ => by simp

example (n : Nat) :
    (PolynomialGenerator.seedLaw (p := 5) 4).real {seed | ∃ j : Nat, j ≤ n ∧
      1 ≤ |RademacherMenshov.blockSum
        (fun i => PolynomialGenerator.centeredObservation (k := 4) (0 : Fin 5 → ℝ) i seed) 0 j|} ≤ 0 := by
  simpa only [populationVariance, populationMean, Pi.zero_apply, Finset.sum_const_zero,
    zero_div, sub_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul] using
      PolynomialGenerator.maximal_tail (p := 5) (by decide) (0 : Fin 5 → ℝ) n 1 (by norm_num)

/-- The exact variance count saturates at the field horizon, without losing
four usable counters to the proof of constant-tail independence. -/
example (data : Fin 5 → ℝ) :
    RademacherMenshov.blockSum
      (fun i => ∫ seed, (PolynomialGenerator.centeredObservation (k := 4) data i seed)^2
        ∂PolynomialGenerator.seedLaw 4) 0 100 = 5*populationVariance data := by
  simpa using PolynomialGenerator.total_variance (by decide : 1 ≤ 4) (by decide : 4 ≤ 5) data 100

example (n : Nat) : LimitedMaximal.maximumPrefixSq (fun _ => (0 : ℝ)) 13 n = 0 := by
  induction n with
  | zero => simp [LimitedMaximal.maximumPrefixSq]
  | succ n ih => simp [LimitedMaximal.maximumPrefixSq, ih, RademacherMenshov.blockSum]

example (n : Nat) (coefficients : PolynomialSeeds.Coefficients n) :
    (PolynomialSeeds.program n).law (some coefficients) / FieldSeeds.successMass n =
      (PolynomialGenerator.seedProgram (p := Seed64.prime) (n*2)).law coefficients :=
  PolynomialSeeds.conditional_success_law n coefficients

example {α : Type*} [MeasurableSpace α] {bad : Set α} (hm : MeasurableSet bad)
    (seed : α) (hbad : seed ∈ bad)
    (delta : ENNReal) (bound : ∀ P : Measure α, IsProbabilityMeasure P → P bad ≤ delta) :
    1 ≤ delta := Randomness.SourceNecessity.failing_seed_forces_unit_slack bad hm seed hbad delta bound

end StochasticTests.LimitedResearch
