-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.Pairwise
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

@[expose] public section

/-! A correction to the frontier proposal's affine-null impossibility claim.
A complete nonconstant affine cycle is a permutation of the population. A
test based on that fact has no false alarm for any population with the null
mean and can reject an alternative. This does not settle an impossibility
theorem over the much larger class of all k-wise independent sequences. -/

namespace Stochastic.AffineTesting

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {p : Nat} [Fact p.Prime]

noncomputable def permutation (seed : Fin p × Fin p) (ha : seed.1 ≠ 0) : Fin p ≃ Fin p := by
  let e := ZMod.finEquiv p
  have ha' : e seed.1 ≠ 0 := by
    intro h
    apply ha
    apply e.injective
    simpa using h
  dsimp only [e] at ha'
  exact {
    toFun := PairwiseGenerator.index seed
    invFun := fun i => e.symm ((e i - e seed.2) / e seed.1)
    left_inv := by
      intro i
      apply e.injective
      dsimp only [e, PairwiseGenerator.index]
      simp only [RingEquiv.apply_symm_apply]
      rw [add_sub_cancel_right, mul_div_cancel_left₀ _ ha']
    right_inv := by
      intro i
      apply e.injective
      dsimp only [e, PairwiseGenerator.index]
      simp only [RingEquiv.apply_symm_apply]
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ ha', sub_add_cancel]}

@[simp] theorem permutation_apply (seed : Fin p × Fin p) (ha : seed.1 ≠ 0) (i : Fin p) :
    permutation seed ha i = PairwiseGenerator.index seed i := rfl

theorem full_cycle_mean (data : Fin p → ℚ) (seed : Fin p × Fin p) (ha : seed.1 ≠ 0) :
    rationalPopulationMean (fun i => data (PairwiseGenerator.index seed i)) =
      rationalPopulationMean data := by
  unfold rationalPopulationMean
  have h := Equiv.sum_comp (permutation seed ha) data
  simpa only [permutation_apply] using congrArg (fun total : ℚ => total / (p : ℚ)) h

/-- This test reads only the observed sequence. It neither reads the seed nor
compares a partial mean against a hidden population-mean oracle. -/
def rejects (observations : Fin p → ℚ) (nullMean : ℚ) : Bool :=
  decide (observations 0 ≠ observations 1 ∧ rationalPopulationMean observations ≠ nullMean)

theorem no_false_alarm (data : Fin p → ℚ) (nullMean : ℚ)
    (hmean : rationalPopulationMean data = nullMean) (seed : Fin p × Fin p) :
    rejects (fun i => data (PairwiseGenerator.index seed i)) nullMean = false := by
  by_cases ha : seed.1 = 0
  · have hconstant (i : Fin p) : PairwiseGenerator.index seed i = seed.2 := by
      simp [PairwiseGenerator.index, ha]
    simp [rejects, hconstant]
  · simp [rejects, full_cycle_mean data seed ha, hmean]

def process (observations : Fin p → ℚ) (nullMean : ℚ) (time : Nat) : ℚ :=
  if time < p then 1 else if rejects observations nullMean then 2 else 0

/-- Under every affine population in the null, the process is deterministically
one before the complete cycle and zero thereafter. In particular it cannot
violate the supermartingale inequality under the null. -/
theorem null_process (data : Fin p → ℚ) (nullMean : ℚ)
    (hmean : rationalPopulationMean data = nullMean) (seed : Fin p × Fin p) (time : Nat) :
    process (fun i => data (PairwiseGenerator.index seed i)) nullMean time =
      if time < p then 1 else 0 := by
  simp [process, no_false_alarm data nullMean hmean seed]

theorem null_process_nonincreasing (data : Fin p → ℚ) (nullMean : ℚ)
    (hmean : rationalPopulationMean data = nullMean) (seed : Fin p × Fin p) (time : Nat) :
    process (fun i => data (PairwiseGenerator.index seed i)) nullMean (time+1) ≤
      process (fun i => data (PairwiseGenerator.index seed i)) nullMean time := by
  rw [null_process data nullMean hmean seed, null_process data nullMean hmean seed]
  by_cases h : time+1 < p
  · have h' : time < p := by omega
    simp [h, h']
  · simp only [h, ↓reduceIte]
    split_ifs <;> norm_num

/-- The actual observation-based process is a supermartingale under every
affine population with the null mean. Its deterministic null behavior makes
the result hold for any filtration on the seed space. -/
theorem null_supermartingale (data : Fin p → ℚ) (nullMean : ℚ)
    (hmean : rationalPopulationMean data = nullMean)
    (history : Filtration Nat (inferInstance : MeasurableSpace (Fin p × Fin p))) :
    Supermartingale
      (fun time seed => ((process (fun i => data (PairwiseGenerator.index seed i))
        nullMean time : ℚ) : ℝ)) history (PairwiseGenerator.seedLaw (p := p)) := by
  have heq (time : Nat) :
      (fun seed => ((process (fun i => data (PairwiseGenerator.index seed i))
        nullMean time : ℚ) : ℝ)) = fun _ => if time < p then (1 : ℝ) else 0 := by
    funext seed
    rw [null_process data nullMean hmean seed time]
    split_ifs <;> norm_num
  have heqAll :
      (fun time seed => ((process (fun i => data (PairwiseGenerator.index seed i))
        nullMean time : ℚ) : ℝ)) = fun time _ => if time < p then (1 : ℝ) else 0 := by
    funext time
    exact heq time
  rw [heqAll]
  refine ⟨?_, ?_, ?_⟩
  · intro time
    exact stronglyMeasurable_const
  · intro i j hij
    change PairwiseGenerator.seedLaw[(fun _ => if j < p then (1 : ℝ) else 0) | history i]
      ≤ᵐ[PairwiseGenerator.seedLaw] (fun _ => if i < p then (1 : ℝ) else 0)
    rw [condExp_const (history.le i)]
    apply ae_of_all
    intro seed
    by_cases hj : j < p
    · have hi : i < p := by omega
      simp [hi, hj]
    · simp only [hj, ↓reduceIte]
      split_ifs <;> norm_num
  · intro time
    exact integrable_const _

def alternative : Fin 3 → ℚ := fun i => (i.val : ℚ) / 4

theorem alternative_mean : rationalPopulationMean alternative = 1/4 := by
  norm_num [rationalPopulationMean, alternative, Fin.sum_univ_succ]

theorem alternative_range (i : Fin 3) : 0 ≤ alternative i ∧ alternative i ≤ 1 := by
  fin_cases i <;> norm_num [alternative]

theorem alternative_rejects : rejects alternative (1/2) = true := by
  simp [rejects, alternative_mean, alternative]

theorem alternative_process_increases : process alternative (1/2) 2 = 1 ∧
    process alternative (1/2) 3 = 2 := by norm_num [process, alternative_rejects]

/-- A positive alternative occurs on the identity affine seed, which has
positive mass in the uniform field-seed law. -/
theorem alternative_seed_rejects :
    rejects (fun i => alternative (PairwiseGenerator.index (p := 3) (1, 0) i)) (1/2) = true := by
  simpa [PairwiseGenerator.index] using alternative_rejects

/-- The counterexample has power under the same uniform affine seed law:
its terminal expected value is strictly larger than its initial value. -/
theorem alternative_expected_value :
    (∫ seed, ((process (fun i => alternative (PairwiseGenerator.index (p := 3) seed i))
      (1/2) 3 : ℚ) : ℝ) ∂PairwiseGenerator.seedLaw) = 4/3 := by
  have htwo : (ZMod.finEquiv 3).symm (2 : ZMod 3) = (2 : Fin 3) := by decide
  rw [PairwiseGenerator.seedLaw, PMF.integral_eq_sum]
  simp only [PairwiseGenerator.seed_mass, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Fintype.sum_prod_type, Fin.sum_univ_three, smul_eq_mul]
  norm_num [process, rejects, rationalPopulationMean, alternative,
    PairwiseGenerator.index, Fin.sum_univ_three, htwo]

end Stochastic.AffineTesting
