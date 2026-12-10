-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Statistics.PowerVarianceTree
public import Stochastic.Expectation

@[expose] public section

/-! Horizon-independent maximal tails from even interval moments.
The result applies directly to the finite branching semantics of executable
programs. It needs no martingale or conditional-independence hypothesis.
The interval-moment hypothesis can be obtained by limited-moment transfer. -/

namespace Stochastic.PowerMaximal

open MeasureTheory PowerInequalities RademacherMenshov

set_option maxHeartbeats 2000000

noncomputable def maximalCoefficient (m : Nat) : ℝ :=
  parentCoefficient m*(1+2*childCoefficient m)

noncomputable def crossed {Ω : Type*} (path : Ω → Nat → ℝ) (horizon : Nat)
    (threshold : ℝ) (value : Ω) : ℝ := by
  classical
  exact if ∃ k : Nat, k ≤ horizon ∧ threshold ≤ |path value k-path value 0| then 1 else 0

theorem energy_expect_le {Ω : Type*} (p : Program Ω) (path : Ω → Nat → ℝ)
    (m horizon : Nat) (w : Nat → ℝ) (constant : ℝ)
    (hmoment : ∀ offset length : Nat, offset+length ≤ horizon →
      p.expect (fun value => |path value (offset+length)-path value offset|^(2*m)) ≤
        constant*(blockSum w offset length)^m)
    {offset length : Nat} (tree : VarianceTree.Tree w offset length) (hN : offset+length ≤ horizon) :
    p.expect (fun value => PowerVarianceTree.energy m tree (path value)) ≤
      constant*PowerVarianceTree.varianceEnergy m tree := by
  revert hN
  induction tree with
  | leaf =>
    intro hN
    simp only [PowerVarianceTree.energy,PowerVarianceTree.varianceEnergy,Program.expect_const,mul_zero]
    exact le_rfl
  | @node offset length j hj hjn hl hr left right ihleft ihright =>
    intro hN
    have hleftindex : offset+j-1 = offset+(j-1) := by omega
    have hrightindex : (offset+j)+(length-j) = offset+length := by omega
    have hleft := hmoment offset (j-1) (by omega)
    have hright := hmoment (offset+j) (length-j) (by omega)
    rw [hrightindex] at hright
    have hchild := mul_le_mul_of_nonneg_left
      (add_le_add (ihleft (by omega)) (ihright (by omega))) (childCoefficient_nonneg m)
    simp only [PowerVarianceTree.energy,PowerVarianceTree.varianceEnergy,hleftindex]
    rw [Program.expect_add,Program.expect_add,Program.expect_mul,Program.expect_add]
    calc
      _ ≤ constant*(blockSum w offset (j-1))^m+
          constant*(blockSum w (offset+j) (length-j))^m+
          childCoefficient m*(constant*PowerVarianceTree.varianceEnergy m left+
            constant*PowerVarianceTree.varianceEnergy m right) := add_le_add (add_le_add hleft hright) hchild
      _ = _ := by ring

theorem energy_expect_bound {Ω : Type*} (p : Program Ω) (path : Ω → Nat → ℝ)
    (m horizon : Nat) (hm : 2 ≤ m) (w : Nat → ℝ) (hw : ∀ i, 0 ≤ w i)
    (constant : ℝ) (hconstant : 0 ≤ constant)
    (hmoment : ∀ offset length : Nat, offset+length ≤ horizon →
      p.expect (fun value => |path value (offset+length)-path value offset|^(2*m)) ≤
        constant*(blockSum w offset length)^m)
    {offset length : Nat} (tree : VarianceTree.Tree w offset length) (hN : offset+length ≤ horizon) :
    p.expect (fun value => PowerVarianceTree.energy m tree (path value)) ≤
      2*constant*(blockSum w offset length)^m := by
  calc
    _ ≤ constant*PowerVarianceTree.varianceEnergy m tree := energy_expect_le p path m horizon w constant hmoment tree hN
    _ ≤ constant*(2*(blockSum w offset length)^m) :=
      mul_le_mul_of_nonneg_left (PowerVarianceTree.varianceEnergy_le m hm hw tree) hconstant
    _ = _ := by ring

theorem anytime_indicator {Ω : Type*} (p : Program Ω) (path : Ω → Nat → ℝ)
    (m horizon : Nat) (hm : 2 ≤ m) (w : Nat → ℝ) (hw : ∀ i, 0 ≤ w i)
    (constant : ℝ) (hconstant : 0 ≤ constant)
    (hmoment : ∀ offset length : Nat, offset+length ≤ horizon →
      p.expect (fun value => |path value (offset+length)-path value offset|^(2*m)) ≤
        constant*(blockSum w offset length)^m)
    (threshold : ℝ) (hthreshold : 0 < threshold) :
    p.expect (crossed path horizon threshold) ≤
      maximalCoefficient m*constant*(blockSum w 0 horizon)^m/threshold^(2*m) := by
  let tree := VarianceTree.build w hw 0 horizon
  have hC := parentCoefficient_nonneg m
  have hq := childCoefficient_nonneg m
  have hpoint (value : Ω) : threshold^(2*m)*crossed path horizon threshold value ≤
      parentCoefficient m*|path value horizon-path value 0|^(2*m)+
        childCoefficient m*parentCoefficient m*PowerVarianceTree.energy m tree (path value) := by
    unfold crossed
    split_ifs with h
    · obtain ⟨k,hk,ht⟩ := h
      simp only [mul_one]
      have hpower := pow_le_pow_left₀ hthreshold.le ht (2*m)
      exact hpower.trans (by simpa only [Nat.zero_add] using
        PowerVarianceTree.prefix_envelope m hm tree (path value) k hk)
    · simp only [mul_zero]
      exact add_nonneg (mul_nonneg hC (by positivity))
        (mul_nonneg (mul_nonneg hq hC) (PowerVarianceTree.energy_nonneg m tree (path value)))
  have h := p.expect_mono hpoint
  rw [Program.expect_mul,Program.expect_add,Program.expect_mul,Program.expect_mul] at h
  have hwhole := hmoment 0 horizon (by omega)
  simp only [Nat.zero_add] at hwhole
  have henergy := energy_expect_bound p path m horizon hm w hw constant hconstant hmoment tree (by omega)
  have hupper := add_le_add (mul_le_mul_of_nonneg_left hwhole hC)
    (mul_le_mul_of_nonneg_left henergy (mul_nonneg hq hC))
  have hfinal : threshold^(2*m)*p.expect (crossed path horizon threshold) ≤
      maximalCoefficient m*constant*(blockSum w 0 horizon)^m := by
    calc
      _ ≤ _ := h.trans hupper
      _ = _ := by unfold maximalCoefficient; ring
  apply (le_div_iff₀ (by positivity : 0 < threshold^(2*m))).mpr
  rw [mul_comm]
  exact hfinal

theorem crossed_probability {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (p : Program Ω) (path : Ω → Nat → ℝ) (horizon : Nat) (threshold : ℝ) :
    p.expect (crossed path horizon threshold) =
      p.law.toMeasure.real {value | ∃ k : Nat, k ≤ horizon ∧ threshold ≤ |path value k-path value 0|} := by
  have hs : MeasurableSet {value | ∃ k : Nat, k ≤ horizon ∧ threshold ≤ |path value k-path value 0|} :=
    MeasurableSet.of_discrete
  have hf : crossed path horizon threshold =
      {value | ∃ k : Nat, k ≤ horizon ∧ threshold ≤ |path value k-path value 0|}.indicator (fun _ => (1 : ℝ)) := by
    funext value
    rw [Set.indicator_apply]
    rfl
  rw [Program.expect_eq_integral,hf,integral_indicator_const 1 hs]
  simp only [smul_eq_mul,mul_one]

theorem anytime_probability {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (p : Program Ω) (path : Ω → Nat → ℝ) (m horizon : Nat) (hm : 2 ≤ m)
    (w : Nat → ℝ) (hw : ∀ i, 0 ≤ w i) (constant : ℝ) (hconstant : 0 ≤ constant)
    (hmoment : ∀ offset length : Nat, offset+length ≤ horizon →
      p.expect (fun value => |path value (offset+length)-path value offset|^(2*m)) ≤
        constant*(blockSum w offset length)^m)
    (threshold : ℝ) (hthreshold : 0 < threshold) :
    p.law.toMeasure.real {value | ∃ k : Nat, k ≤ horizon ∧ threshold ≤ |path value k-path value 0|} ≤
      maximalCoefficient m*constant*(blockSum w 0 horizon)^m/threshold^(2*m) := by
  rw [← crossed_probability]
  exact anytime_indicator p path m horizon hm w hw constant hconstant hmoment threshold hthreshold

theorem crossed_probability_measurable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : Program Ω) (path : Ω → Nat → ℝ) (hpath : ∀ k, Measurable (fun value => path value k))
    (horizon : Nat) (threshold : ℝ) :
    p.expect (crossed path horizon threshold) =
      p.law.toMeasure.real {value | ∃ k : Nat, k ≤ horizon ∧ threshold ≤ |path value k-path value 0|} := by
  have hsets (k : Nat) : MeasurableSet
      {value | k ≤ horizon ∧ threshold ≤ |path value k-path value 0|} := by
    by_cases hk : k ≤ horizon
    · have habs : Measurable (fun value => |path value k-path value 0|) := by
        simpa only [Real.norm_eq_abs,Pi.sub_apply] using ((hpath k).sub (hpath 0)).norm
      simpa only [hk,true_and] using measurableSet_le (measurable_const (a := threshold)) habs
    · simpa only [hk,false_and,Set.ofPred_false] using (MeasurableSet.empty : MeasurableSet (∅ : Set Ω))
  have hs : MeasurableSet {value | ∃ k : Nat, k ≤ horizon ∧ threshold ≤ |path value k-path value 0|} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion hsets
  have hf : crossed path horizon threshold =
      {value | ∃ k : Nat, k ≤ horizon ∧ threshold ≤ |path value k-path value 0|}.indicator (fun _ => (1 : ℝ)) := by
    funext value
    rw [Set.indicator_apply]
    rfl
  rw [Program.expect_eq_integral,hf,integral_indicator_const 1 hs]
  simp only [smul_eq_mul,mul_one]

theorem anytime_probability_measurable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : Program Ω) (path : Ω → Nat → ℝ) (hpath : ∀ k, Measurable (fun value => path value k))
    (m horizon : Nat) (hm : 2 ≤ m) (w : Nat → ℝ) (hw : ∀ i, 0 ≤ w i)
    (constant : ℝ) (hconstant : 0 ≤ constant)
    (hmoment : ∀ offset length : Nat, offset+length ≤ horizon →
      p.expect (fun value => |path value (offset+length)-path value offset|^(2*m)) ≤
        constant*(blockSum w offset length)^m)
    (threshold : ℝ) (hthreshold : 0 < threshold) :
    p.law.toMeasure.real {value | ∃ k : Nat, k ≤ horizon ∧ threshold ≤ |path value k-path value 0|} ≤
      maximalCoefficient m*constant*(blockSum w 0 horizon)^m/threshold^(2*m) := by
  rw [← crossed_probability_measurable p path hpath]
  exact anytime_indicator p path m horizon hm w hw constant hconstant hmoment threshold hthreshold

end Stochastic.PowerMaximal
