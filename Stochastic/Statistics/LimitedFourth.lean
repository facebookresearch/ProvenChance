-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Statistics.LimitedMaximal
public import Stochastic.Statistics.MomentPolynomial

@[expose] public section

/-! Fourth-moment maximal bounds for four-wise independent observations.
The second-moment maximal theorem needs only marginal second moments; this
stronger conclusion additionally requires the terminal fourth moment to be
integrable. The `L⁴` corollary derives that requirement from the marginals.
No independence of block sums or conditional independence is assumed. -/

namespace Stochastic.LimitedMaximal

open MeasureTheory ProbabilityTheory RademacherMenshov
open scoped BigOperators ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Nat → Ω → ℝ}

theorem maximum_fourth_envelope {w : Nat → ℝ} {offset length : Nat}
    (tree : VarianceTree.Tree w offset length) (x : Nat → ℝ) :
    (maximumPrefixSq x offset length)^2 ≤
      4096*VarianceTree.energy tree (partialSum x) + 8*(blockSum x offset length)^4 := by
  let E := 512*VarianceTree.energy tree (partialSum x)
  have hE : 0 ≤ E := mul_nonneg (by norm_num) (VarianceTree.energy_nonneg tree _)
  have hbound : maximumPrefixSq x offset length ≤
      2*Real.sqrt E+2*(blockSum x offset length)^2 := by
    apply maximum_le_bound _ _ _ _ (by positivity)
    intro k hk
    have h := VarianceTree.prefix_square_envelope tree (partialSum x) k hk
    rw [partialSum_block, partialSum_block] at h
    exact h
  have hsq := pow_le_pow_left₀ (maximumPrefixSq_nonneg x offset length) hbound 2
  have hsqrt := Real.sq_sqrt hE
  have hdiff := sq_nonneg (Real.sqrt E-(blockSum x offset length)^2)
  dsimp [E] at *
  nlinarith

theorem maximum_fourth_integrable (hX : CenteredFourWise X P) (offset length : Nat)
    (hterminal : Integrable (fun omega => (blockSum (fun i => X i omega) offset length)^4) P) :
    Integrable (fun omega => (maximumPrefixSq (fun i => X i omega) offset length)^2) P := by
  let := hX.independent.probability
  let w (i : Nat) := ∫ omega, (X i omega)^2 ∂P
  have hw (i : Nat) : 0 ≤ w i := integral_nonneg (fun _ => sq_nonneg _)
  let tree := VarianceTree.build w hw offset length
  have henvelope : Integrable (fun omega =>
      4096*VarianceTree.energy tree (partialSum (fun i => X i omega)) +
      8*(blockSum (fun i => X i omega) offset length)^4) P := by
    simpa only [Pi.add_def] using
      ((energy_integrable hX tree).const_mul 4096).add (hterminal.const_mul 8)
  apply henvelope.mono' ((maximum_integrable hX offset length).aestronglyMeasurable.pow 2)
  exact ae_of_all _ fun omega => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact maximum_fourth_envelope tree _

/-- An explicit fourth-moment maximal inequality with unequal variances and
arbitrary offsets, also valid for the zero horizon and zero variance. -/
theorem maximum_fourth_moment (hX : CenteredFourWise X P) (offset length : Nat)
    (hterminal : Integrable (fun omega => (blockSum (fun i => X i omega) offset length)^4) P) :
    (∫ omega, (maximumPrefixSq (fun i => X i omega) offset length)^2 ∂P) ≤
      8192*(blockSum (fun i => ∫ omega, (X i omega)^2 ∂P) offset length)^2 +
      8*(∫ omega, (blockSum (fun i => X i omega) offset length)^4 ∂P) := by
  let := hX.independent.probability
  let w (i : Nat) := ∫ omega, (X i omega)^2 ∂P
  have hw (i : Nat) : 0 ≤ w i := integral_nonneg (fun _ => sq_nonneg _)
  let tree := VarianceTree.build w hw offset length
  have hE := (energy_integrable hX tree).const_mul 4096
  have hT := hterminal.const_mul 8
  have hint : Integrable (fun omega =>
      4096*VarianceTree.energy tree (partialSum (fun i => X i omega)) +
      8*(blockSum (fun i => X i omega) offset length)^4) P := by
    simpa only [Pi.add_def] using hE.add hT
  apply (integral_mono (maximum_fourth_integrable hX offset length hterminal) hint
    (fun omega => maximum_fourth_envelope tree (fun i => X i omega))).trans
  rw [integral_add hE hT, integral_const_mul, integral_const_mul, energy_integral hX]
  nlinarith [VarianceTree.varianceEnergy_le hw tree]

theorem terminal_fourth_integrable (hX : CenteredFourWise X P)
    (hLp : ∀ i, MemLp (X i) 4 P) (offset length : Nat) :
    Integrable (fun omega => (blockSum (fun i => X i omega) offset length)^4) P := by
  let := hX.independent.probability
  have hblock : MemLp (fun omega => blockSum (fun i => X i omega) offset length) 4 P :=
    memLp_finsetSum _ (fun i _ => hLp (offset+i))
  exact MomentPolynomial.power_integrable hblock (by decide : 4 ≤ 4)

theorem maximal_fourth_tail (hX : CenteredFourWise X P) (offset length : Nat)
    (hterminal : Integrable (fun omega => (blockSum (fun i => X i omega) offset length)^4) P)
    (t : ℝ) (ht : 0 < t) :
    P.real {omega | ∃ k : Nat, k ≤ length ∧
      t ≤ |blockSum (fun i => X i omega) offset k|} ≤
      (8192*(blockSum (fun i => ∫ omega, (X i omega)^2 ∂P) offset length)^2 +
        8*(∫ omega, (blockSum (fun i => X i omega) offset length)^4 ∂P))/t^4 := by
  let := hX.independent.probability
  have hnonneg : 0 ≤ᵐ[P] (fun omega =>
      (maximumPrefixSq (fun i => X i omega) offset length)^2) :=
    ae_of_all _ (fun _ => sq_nonneg _)
  have hmark := mul_meas_ge_le_integral_of_nonneg hnonneg
    (maximum_fourth_integrable hX offset length hterminal) (t^4)
  have hsub : {omega | ∃ k : Nat, k ≤ length ∧
      t ≤ |blockSum (fun i => X i omega) offset k|} ⊆
      {omega | t^4 ≤ (maximumPrefixSq (fun i => X i omega) offset length)^2} := by
    rintro omega ⟨k, hk, hkt⟩
    have hsq : t^2 ≤ (blockSum (fun i => X i omega) offset k)^2 := by
      nlinarith [sq_abs (blockSum (fun i => X i omega) offset k)]
    have hle := hsq.trans (prefix_le_maximum _ _ _ _ hk)
    have hfourth := pow_le_pow_left₀ (sq_nonneg t) hle 2
    change t^4 ≤ (maximumPrefixSq (fun i => X i omega) offset length)^2
    simpa only [← pow_mul, show (2 : Nat)*2 = 4 by decide] using hfourth
  have hmono := mul_le_mul_of_nonneg_left (measureReal_mono (μ := P) hsub)
    (by positivity : 0 ≤ t^4)
  apply (le_div_iff₀ (pow_pos ht 4)).mpr
  rw [mul_comm]
  exact (hmono.trans hmark).trans (maximum_fourth_moment hX offset length hterminal)

end Stochastic.LimitedMaximal
