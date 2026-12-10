-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.LimitedMoments
public import Stochastic.Statistics.VarianceTree
public import Mathlib.Algebra.BigOperators.Intervals
public import Stochastic.Analysis.SquareRoot

@[expose] public section

namespace Stochastic.LimitedMaximal

open MeasureTheory ProbabilityTheory RademacherMenshov
open scoped BigOperators ENNReal

variable {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {P : Measure Ω} {X : ι → Ω → ℝ}

omit [DecidableEq ι] in
private theorem square_sum (S : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ S, f i)^2 = ∑ i ∈ S, ∑ j ∈ S, f i * f j := by
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

omit [DecidableEq ι] in
private theorem double_sum_mul (S T : Finset ι) (f g : ι → ι → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, f i j) * (∑ r ∈ T, ∑ s ∈ T, g r s) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ r ∈ T, ∑ s ∈ T, f i j * g r s := by
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]

/-- Four-wise independence with finite variance and zero marginal means.
No fourth moment of a single observation is required. -/
structure CenteredFourWise (X : ι → Ω → ℝ) (P : Measure Ω) : Prop where
  independent : LimitedIndependent 4 X P
  square_integrable : ∀ i, MemLp (X i) 2 P
  centered : ∀ i, (∫ omega, X i omega ∂P) = 0

namespace CenteredFourWise

theorem pair_moment (hX : CenteredFourWise X P) (i j : ι) :
    (∫ omega, X i omega * X j omega ∂P) =
      if i = j then ∫ omega, (X i omega)^2 ∂P else 0 := by
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte, pow_two]
  · rw [(hX.independent.independent (by decide) i j hij).integral_fun_mul_eq_mul_integral
      (hX.square_integrable i).aestronglyMeasurable
      (hX.square_integrable j).aestronglyMeasurable, hX.centered i, hX.centered j]
    simp [hij]

theorem pair_products_independent (hX : CenteredFourWise X P) (i j r s : ι)
    (hir : i ≠ r) (his : i ≠ s) (hjr : j ≠ r) (hjs : j ≠ s) :
    IndepFun (fun omega => X i omega * X j omega)
      (fun omega => X r omega * X s omega) P := by
  simpa only [Function.comp_def, Pi.mul_def] using
    (hX.independent.independent_pairs (by decide)
      (fun i => (hX.square_integrable i).aemeasurable) i j r s hir his hjr hjs).comp
      (measurable_fst.mul measurable_snd) (measurable_fst.mul measurable_snd)

theorem mixed_fourth_integrable (hX : CenteredFourWise X P) (i j r s : ι)
    (hir : i ≠ r) (his : i ≠ s) (hjr : j ≠ r) (hjs : j ≠ s) :
    Integrable (fun omega => (X i omega * X j omega) * (X r omega * X s omega)) P :=
  (hX.pair_products_independent i j r s hir his hjr hjs).integrable_mul
    ((hX.square_integrable i).integrable_mul (hX.square_integrable j))
    ((hX.square_integrable r).integrable_mul (hX.square_integrable s))

theorem mixed_fourth_moment (hX : CenteredFourWise X P) (i j r s : ι)
    (hir : i ≠ r) (his : i ≠ s) (hjr : j ≠ r) (hjs : j ≠ s) :
    (∫ omega, (X i omega * X j omega) * (X r omega * X s omega) ∂P) =
      (if i = j then ∫ omega, (X i omega)^2 ∂P else 0) *
      (if r = s then ∫ omega, (X r omega)^2 ∂P else 0) := by
  rw [(hX.pair_products_independent i j r s hir his hjr hjs).integral_fun_mul_eq_mul_integral
    ((hX.square_integrable i).integrable_mul (hX.square_integrable j)).aestronglyMeasurable
    ((hX.square_integrable r).integrable_mul (hX.square_integrable s)).aestronglyMeasurable,
    hX.pair_moment i j, hX.pair_moment r s]

theorem disjoint_squares_integrable (hX : CenteredFourWise X P) (S T : Finset ι)
    (hST : Disjoint S T) :
    Integrable (fun omega => (∑ i ∈ S, X i omega)^2 * (∑ i ∈ T, X i omega)^2) P := by
  have hcross {i j : ι} (hi : i ∈ S) (hj : j ∈ T) : i ≠ j := by
    intro h
    subst j
    exact Finset.disjoint_left.mp hST hi hj
  have hexp (omega : Ω) : (∑ i ∈ S, X i omega)^2 * (∑ i ∈ T, X i omega)^2 =
      ∑ i ∈ S, ∑ j ∈ S, ∑ r ∈ T, ∑ s ∈ T,
        (X i omega * X j omega) * (X r omega * X s omega) := by
    rw [square_sum S (fun i => X i omega), square_sum T (fun i => X i omega)]
    exact double_sum_mul S T (fun i j => X i omega * X j omega)
      (fun r s => X r omega * X s omega)
  simp_rw [hexp]
  exact integrable_finsetSum S fun i hi => integrable_finsetSum S fun j hj =>
    integrable_finsetSum T fun r hr => integrable_finsetSum T fun s hs =>
      hX.mixed_fourth_integrable i j r s
        (hcross hi hr) (hcross hi hs) (hcross hj hr) (hcross hj hs)

/-- Disjoint sums have factored mixed squares under four-wise independence.
This uses only second marginal moments, including when indices repeat inside
either square. The sums themselves need not be independent. -/
theorem disjoint_squares_moment (hX : CenteredFourWise X P) (S T : Finset ι)
    (hST : Disjoint S T) :
    (∫ omega, (∑ i ∈ S, X i omega)^2 * (∑ i ∈ T, X i omega)^2 ∂P) =
      (∑ i ∈ S, ∫ omega, (X i omega)^2 ∂P) *
      (∑ i ∈ T, ∫ omega, (X i omega)^2 ∂P) := by
  let v (i : ι) := ∫ omega, (X i omega)^2 ∂P
  have hcross {i j : ι} (hi : i ∈ S) (hj : j ∈ T) : i ≠ j := by
    intro h
    subst j
    exact Finset.disjoint_left.mp hST hi hj
  have hint (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S)
      (r : ι) (hr : r ∈ T) (s : ι) (hs : s ∈ T) :
      Integrable (fun omega => (X i omega * X j omega) * (X r omega * X s omega)) P :=
    hX.mixed_fourth_integrable i j r s
      (hcross hi hr) (hcross hi hs) (hcross hj hr) (hcross hj hs)
  have hexp (omega : Ω) : (∑ i ∈ S, X i omega)^2 * (∑ i ∈ T, X i omega)^2 =
      ∑ i ∈ S, ∑ j ∈ S, ∑ r ∈ T, ∑ s ∈ T,
        (X i omega * X j omega) * (X r omega * X s omega) := by
    rw [square_sum S (fun i => X i omega), square_sum T (fun i => X i omega)]
    exact double_sum_mul S T (fun i j => X i omega * X j omega)
      (fun r s => X r omega * X s omega)
  have hintegral : (∫ omega, (∑ i ∈ S, X i omega)^2 * (∑ i ∈ T, X i omega)^2 ∂P) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ r ∈ T, ∑ s ∈ T,
        (if i = j then v i else 0) * (if r = s then v r else 0) := by
    simp_rw [hexp]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro j hj
        rw [integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro r hr
          rw [integral_finsetSum]
          · apply Finset.sum_congr rfl
            intro s hs
            exact hX.mixed_fourth_moment i j r s
              (hcross hi hr) (hcross hi hs) (hcross hj hr) (hcross hj hs)
          · exact fun s hs => hint i hi j hj r hr s hs
        · exact fun r hr => integrable_finsetSum T fun s hs => hint i hi j hj r hr s hs
      · exact fun j hj => integrable_finsetSum T fun r hr =>
          integrable_finsetSum T fun s hs => hint i hi j hj r hr s hs
    · exact fun i hi => integrable_finsetSum S fun j hj =>
        integrable_finsetSum T fun r hr => integrable_finsetSum T fun s hs =>
          hint i hi j hj r hr s hs
  have hdiag (U : Finset ι) : (∑ i ∈ U, ∑ j ∈ U, if i = j then v i else 0) =
      ∑ i ∈ U, v i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [hi]
  rw [hintegral]
  calc
    _ = (∑ i ∈ S, ∑ j ∈ S, if i = j then v i else 0) *
        (∑ r ∈ T, ∑ s ∈ T, if r = s then v r else 0) := by
      exact (double_sum_mul S T (fun i j => if i = j then v i else 0)
        (fun r s => if r = s then v r else 0)).symm
    _ = _ := by rw [hdiag, hdiag]

end CenteredFourWise

section Blocks

variable {X : Nat → Ω → ℝ}

theorem blockSum_eq_Ico (x : Nat → ℝ) (offset length : Nat) :
    blockSum x offset length = ∑ i ∈ Finset.Ico offset (offset+length), x i := by
  simp only [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, blockSum]

theorem block_cross_integrable (hX : CenteredFourWise X P) (offset a b : Nat) :
    Integrable (fun omega => (blockSum (fun i => X i omega) offset a)^2 *
      (blockSum (fun i => X i omega) (offset+a) b)^2) P := by
  simp_rw [blockSum_eq_Ico]
  exact hX.disjoint_squares_integrable _ _ (Finset.Ico_disjoint_Ico_consecutive _ _ _)

theorem block_cross_moment (hX : CenteredFourWise X P) (offset a b : Nat) :
    (∫ omega, (blockSum (fun i => X i omega) offset a)^2 *
      (blockSum (fun i => X i omega) (offset+a) b)^2 ∂P) =
      blockSum (fun i => ∫ omega, (X i omega)^2 ∂P) offset a *
      blockSum (fun i => ∫ omega, (X i omega)^2 ∂P) (offset+a) b := by
  simp_rw [blockSum_eq_Ico]
  exact hX.disjoint_squares_moment _ _ (Finset.Ico_disjoint_Ico_consecutive _ _ _)

noncomputable def partialSum (x : Nat → ℝ) (n : Nat) : ℝ := blockSum x 0 n

theorem partialSum_block (x : Nat → ℝ) (offset length : Nat) :
    partialSum x (offset+length) - partialSum x offset = blockSum x offset length := by
  have h := blockSum_add x 0 offset length
  simp only [zero_add] at h
  dsimp [partialSum]
  linarith

theorem node_energy {w : Nat → ℝ} {offset length : Nat} (j : Nat)
    (hj : 1 ≤ j) (hjn : j ≤ length)
    (hl : blockSum w offset (j-1) ≤ blockSum w offset length / 2)
    (hr : blockSum w (offset+j) (length-j) ≤ blockSum w offset length / 2)
    (left : VarianceTree.Tree w offset (j-1))
    (right : VarianceTree.Tree w (offset+j) (length-j)) (x : Nat → ℝ) :
    VarianceTree.energy (.node j hj hjn hl hr left right) (partialSum x) =
      (blockSum x offset (j-1))^2 * (blockSum x (offset+(j-1)) (length-(j-1)))^2 +
      (blockSum x offset j)^2 * (blockSum x (offset+j) (length-j))^2 +
      (3/2)*(VarianceTree.energy left (partialSum x) +
        VarianceTree.energy right (partialSum x)) := by
  have hleftindex : offset+j-1 = offset+(j-1) := by omega
  have hleftwhole : (offset+(j-1))+(length-(j-1)) = offset+length := by omega
  have hrightwhole : (offset+j)+(length-j) = offset+length := by omega
  have hA := partialSum_block x offset (j-1)
  have hC := partialSum_block x (offset+(j-1)) (length-(j-1))
  rw [hleftwhole] at hC
  have hB := partialSum_block x offset j
  have hR := partialSum_block x (offset+j) (length-j)
  rw [hrightwhole] at hR
  simp only [VarianceTree.energy, hleftindex]
  rw [hA, hC, hB, hR]
  ring

theorem energy_integrable (hX : CenteredFourWise X P) {w : Nat → ℝ} {offset length : Nat}
    (tree : VarianceTree.Tree w offset length) :
    Integrable (fun omega => VarianceTree.energy tree (partialSum (fun i => X i omega))) P := by
  let := hX.independent.probability
  induction tree with
  | leaf => simpa only [VarianceTree.energy] using integrable_const (0 : ℝ)
  | @node offset length j hj hjn hl hr left right ihleft ihright =>
    simp_rw [node_energy]
    simpa only [Pi.add_def] using
      ((block_cross_integrable hX offset (j-1) (length-(j-1))).add
        (block_cross_integrable hX offset j (length-j))).add
        ((ihleft.add ihright).const_mul (3/2))

theorem energy_integral (hX : CenteredFourWise X P) {offset length : Nat}
    (tree : VarianceTree.Tree (fun i => ∫ omega, (X i omega)^2 ∂P) offset length) :
    (∫ omega, VarianceTree.energy tree (partialSum (fun i => X i omega)) ∂P) =
      VarianceTree.varianceEnergy tree := by
  induction tree with
  | leaf => simp [VarianceTree.energy, VarianceTree.varianceEnergy]
  | @node offset length j hj hjn hl hr left right ihleft ihright =>
    have hL := block_cross_integrable hX offset (j-1) (length-(j-1))
    have hR := block_cross_integrable hX offset j (length-j)
    have hEleft := energy_integrable hX left
    have hEright := energy_integrable hX right
    have hLR : Integrable (fun omega =>
        (blockSum (fun i => X i omega) offset (j-1))^2 *
          (blockSum (fun i => X i omega) (offset+(j-1)) (length-(j-1)))^2 +
        (blockSum (fun i => X i omega) offset j)^2 *
          (blockSum (fun i => X i omega) (offset+j) (length-j))^2) P := by
      simpa only [Pi.add_def] using hL.add hR
    have hE : Integrable (fun omega =>
        VarianceTree.energy left (partialSum (fun i => X i omega)) +
        VarianceTree.energy right (partialSum (fun i => X i omega))) P := by
      simpa only [Pi.add_def] using hEleft.add hEright
    simp_rw [node_energy]
    rw [integral_add hLR (hE.const_mul (3/2)), integral_add hL hR,
      integral_const_mul, integral_add hEleft hEright, block_cross_moment hX,
      block_cross_moment hX, ihleft, ihright]
    have hleftindex : offset+j-1 = offset+(j-1) := by omega
    simp only [VarianceTree.varianceEnergy, hleftindex]

noncomputable def maximumPrefixSq (x : Nat → ℝ) (offset : Nat) : Nat → ℝ
  | 0 => 0
  | length+1 => max (maximumPrefixSq x offset length) ((blockSum x offset (length+1))^2)

theorem maximumPrefixSq_nonneg (x : Nat → ℝ) (offset length : Nat) :
    0 ≤ maximumPrefixSq x offset length := by
  cases length with
  | zero => simp [maximumPrefixSq]
  | succ length =>
    simp only [maximumPrefixSq]
    exact (sq_nonneg _).trans (le_max_right _ _)

theorem prefix_le_maximum (x : Nat → ℝ) (offset length k : Nat) (hk : k ≤ length) :
    (blockSum x offset k)^2 ≤ maximumPrefixSq x offset length := by
  induction length with
  | zero =>
    have : k = 0 := by omega
    simp [this, maximumPrefixSq]
  | succ length ih =>
    simp only [maximumPrefixSq]
    by_cases hsmall : k ≤ length
    · exact (ih hsmall).trans (le_max_left _ _)
    · have : k = length+1 := by omega
      subst k
      exact le_max_right _ _

theorem maximum_le_bound (x : Nat → ℝ) (offset length : Nat) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ k ≤ length, (blockSum x offset k)^2 ≤ B) :
    maximumPrefixSq x offset length ≤ B := by
  induction length with
  | zero => exact hB
  | succ length ih =>
    simp only [maximumPrefixSq]
    exact max_le (ih (fun k hk => hb k (hk.trans (Nat.le_succ length))))
      (hb (length+1) (Nat.le_refl _))

theorem maximum_integrable (hX : CenteredFourWise X P) (offset length : Nat) :
    Integrable (fun omega => maximumPrefixSq (fun i => X i omega) offset length) P := by
  let := hX.independent.probability
  induction length with
  | zero => simpa only [maximumPrefixSq] using integrable_const (0 : ℝ)
  | succ length ih =>
    simpa only [maximumPrefixSq, Pi.sup_def] using
      ih.sup (block_memLp hX.square_integrable offset (length+1)).integrable_sq

theorem CenteredFourWise.orthogonal (hX : CenteredFourWise X P) : Orthogonal X P := by
  refine ⟨hX.square_integrable, ?_⟩
  intro i j hij
  rw [hX.pair_moment]
  simp [hij]

theorem sqrt_energy_mean (hX : CenteredFourWise X P) {offset length : Nat}
    (tree : VarianceTree.Tree (fun i => ∫ omega, (X i omega)^2 ∂P) offset length) :
    (∫ omega, Real.sqrt (512*VarianceTree.energy tree
      (partialSum (fun i => X i omega))) ∂P) ≤
      32 * blockSum (fun i => ∫ omega, (X i omega)^2 ∂P) offset length := by
  let := hX.independent.probability
  have hw (i : Nat) : 0 ≤ ∫ omega, (X i omega)^2 ∂P := integral_nonneg (fun _ => sq_nonneg _)
  have hpos : 0 ≤ᵐ[P] (fun omega => 512*VarianceTree.energy tree
      (partialSum (fun i => X i omega))) :=
    ae_of_all _ (fun omega => mul_nonneg (by norm_num) (VarianceTree.energy_nonneg tree _))
  apply IntegralBounds.sqrt_mean_le ((energy_integrable hX tree).const_mul 512) hpos
    (32*blockSum (fun i => ∫ omega, (X i omega)^2 ∂P) offset length)
    (mul_nonneg (by norm_num) (VarianceTree.block_nonneg _ hw _ _))
  rw [integral_const_mul, energy_integral hX]
  nlinarith [VarianceTree.varianceEnergy_le hw tree]

/-- A log-free maximal inequality under four-wise independence with only
finite second marginal moments. The constant 66 is explicit, including zero
variance, zero horizon, unequal variances and arbitrary starting offsets. -/
theorem maximum_second_moment (hX : CenteredFourWise X P) (offset length : Nat) :
    (∫ omega, maximumPrefixSq (fun i => X i omega) offset length ∂P) ≤
      66 * blockSum (fun i => ∫ omega, (X i omega)^2 ∂P) offset length := by
  let := hX.independent.probability
  let w (i : Nat) := ∫ omega, (X i omega)^2 ∂P
  have hw (i : Nat) : 0 ≤ w i := integral_nonneg (fun _ => sq_nonneg _)
  let tree := VarianceTree.build w hw offset length
  have hE : Integrable (fun omega => 512*VarianceTree.energy tree
      (partialSum (fun i => X i omega))) P := (energy_integrable hX tree).const_mul 512
  have hEpos : 0 ≤ᵐ[P] (fun omega => 512*VarianceTree.energy tree
      (partialSum (fun i => X i omega))) :=
    ae_of_all _ (fun omega => mul_nonneg (by norm_num) (VarianceTree.energy_nonneg tree _))
  have hQ := MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (IntegralBounds.sqrt_memLp_two hE hEpos)
  have htotal := (block_memLp hX.square_integrable offset length).integrable_sq
  have henvelope : Integrable (fun omega =>
      2*Real.sqrt (512*VarianceTree.energy tree (partialSum (fun i => X i omega))) +
      2*(blockSum (fun i => X i omega) offset length)^2) P := by
    simpa only [Pi.add_def] using (hQ.const_mul 2).add (htotal.const_mul 2)
  have hbound (omega : Ω) : maximumPrefixSq (fun i => X i omega) offset length ≤
      2*Real.sqrt (512*VarianceTree.energy tree (partialSum (fun i => X i omega))) +
      2*(blockSum (fun i => X i omega) offset length)^2 := by
    apply maximum_le_bound _ _ _ _ (by positivity)
    intro k hk
    have h := VarianceTree.prefix_square_envelope tree (partialSum (fun i => X i omega)) k hk
    rw [partialSum_block, partialSum_block] at h
    exact h
  apply (integral_mono (maximum_integrable hX offset length) henvelope hbound).trans
  rw [integral_add (hQ.const_mul 2) (htotal.const_mul 2), integral_const_mul,
    integral_const_mul, block_second_moment hX.orthogonal]
  linarith [sqrt_energy_mean hX tree]

theorem maximal_tail (hX : CenteredFourWise X P) (offset length : Nat) (t : ℝ) (ht : 0 < t) :
    P.real {omega | ∃ k : Nat, k ≤ length ∧
      t ≤ |blockSum (fun i => X i omega) offset k|} ≤
      66 * blockSum (fun i => ∫ omega, (X i omega)^2 ∂P) offset length / t^2 := by
  let := hX.independent.probability
  have hnonneg : 0 ≤ᵐ[P] (fun omega => maximumPrefixSq (fun i => X i omega) offset length) :=
    ae_of_all _ (fun omega => maximumPrefixSq_nonneg _ _ _)
  have hmark := mul_meas_ge_le_integral_of_nonneg hnonneg
    (maximum_integrable hX offset length) (t^2)
  have hsub : {omega | ∃ k : Nat, k ≤ length ∧
      t ≤ |blockSum (fun i => X i omega) offset k|} ⊆
      {omega | t^2 ≤ maximumPrefixSq (fun i => X i omega) offset length} := by
    rintro omega ⟨k, hk, hkt⟩
    have hsq : t^2 ≤ (blockSum (fun i => X i omega) offset k)^2 := by
      nlinarith [sq_abs (blockSum (fun i => X i omega) offset k)]
    exact hsq.trans (prefix_le_maximum _ _ _ _ hk)
  have hmono := mul_le_mul_of_nonneg_left (measureReal_mono (μ := P) hsub) (sq_nonneg t)
  apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
  rw [mul_comm]
  exact (hmono.trans hmark).trans (maximum_second_moment hX offset length)

end Blocks

end Stochastic.LimitedMaximal
