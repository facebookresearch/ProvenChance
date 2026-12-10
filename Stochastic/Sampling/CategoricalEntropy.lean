-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.CategoricalExpectation
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section
namespace Stochastic.CategoricalDigits
open Filter MeasureTheory
open scoped Topology BigOperators ENNReal

theorem log_chord (y : ℝ) (hy1 : 1 ≤ y) (hy2 : y ≤ 2) :
    (y-1)*Real.log 2 ≤ Real.log y := by
  have hconc : ConcaveOn ℝ (Set.Ioi 0) Real.log :=
    StrictConcaveOn.concaveOn strictConcaveOn_log_Ioi
  have hc := hconc.2
    (by norm_num : (1:ℝ) ∈ Set.Ioi 0) (by norm_num : (2:ℝ) ∈ Set.Ioi 0)
    (show 0 ≤ 2-y by linarith) (show 0 ≤ y-1 by linarith) (show (2-y)+(y-1)=1 by ring)
  have he : (2-y)*(1:ℝ)+(y-1)*2 = y := by ring
  simpa only [smul_eq_mul,Real.log_one,mul_zero,zero_add,he] using hc

theorem scaled_entropy_bound (p : ℝ) (n : Nat) (hp : 0 < p)
    (hx1 : 1 ≤ (2:ℝ)^n*p) (hx2 : (2:ℝ)^n*p ≤ 2) :
    (n:ℝ)*p+2/(2:ℝ)^n ≤ -p*Real.log p/Real.log 2+2*p := by
  have hpw : (0:ℝ) < 2^n := by positivity
  let x := (2:ℝ)^n*p
  have hx : 0 < x := mul_pos hpw hp
  have hy1 : 1 ≤ 2/x := (le_div_iff₀ hx).mpr (by dsimp [x]; nlinarith)
  have hy2 : 2/x ≤ 2 := (div_le_iff₀ hx).mpr (by linarith)
  have hc := log_chord (2/x) hy1 hy2
  rw [Real.log_div (by norm_num : (2:ℝ) ≠ 0) hx.ne'] at hc
  have hlog : Real.log x = (n:ℝ)*Real.log 2+Real.log p := by
    rw [show x=(2:ℝ)^n*p from rfl,Real.log_mul hpw.ne' hp.ne',Real.log_pow]
  rw [hlog] at hc
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have he : (2/x)*p = 2/(2:ℝ)^n := by
    dsimp [x]
    field_simp
  have hc' := mul_le_mul_of_nonneg_right hc hp.le
  have hmul := congrArg (fun value : ℝ => value*Real.log 2) he
  have ht : (n:ℝ)*p+2/(2:ℝ)^n ≤ (-p*Real.log p+2*p*Real.log 2)/Real.log 2 := by
    apply (le_div_iff₀ hl).mpr
    nlinarith
  refine ht.trans_eq ?_
  field_simp


noncomputable def Table.probability {M : Nat} (table : Table M) (i : Fin M) : ℝ :=
  (table.weights i : ℝ)/(table.denominator : ℝ)

noncomputable def Table.labelTerm {M : Nat} (table : Table M) (depth : Nat) (i : Fin M) : ℝ :=
  (table.residue depth i : ℝ)/(table.denominator : ℝ)/(2:ℝ)^depth

noncomputable def Table.labelCost {M : Nat} (table : Table M) (i : Fin M) : ℝ :=
  ∑' depth, table.labelTerm depth i

theorem Table.labelTerm_bound {M : Nat} (table : Table M) (depth : Nat) (i : Fin M) :
    table.labelTerm depth i < 1/(2:ℝ)^depth := by
  have hN : (0:ℝ) < table.denominator := by exact_mod_cast table.positive
  have hr : (table.residue depth i : ℝ) < table.denominator := by exact_mod_cast table.residue_lt depth i
  unfold Table.labelTerm
  apply div_lt_div_of_pos_right ?_ (by positivity)
  exact (div_lt_one hN).mpr hr

theorem Table.labelTerm_summable {M : Nat} (table : Table M) (i : Fin M) :
    Summable (fun depth => table.labelTerm depth i) := by
  have hg : Summable (fun depth : Nat => (1:ℝ)/(2:ℝ)^depth) := by
    simpa only [div_pow,one_pow] using summable_geometric_two
  exact Summable.of_nonneg_of_le (fun _ => by unfold Table.labelTerm; positivity)
    (fun depth => (table.labelTerm_bound depth i).le) hg

theorem Table.labelTerm_early {M : Nat} (table : Table M) (depth : Nat) (i : Fin M)
    (h : 2^depth*table.weights i < table.denominator) :
    table.labelTerm depth i = table.probability i := by
  unfold Table.labelTerm Table.residue Table.probability
  rw [Nat.mod_eq_of_lt h,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

/-- The residual geometric tail is strictly below the full binary tail.
Its first residual is already strictly below one, including dyadic masses. -/
theorem Table.labelCost_prefix_bound {M : Nat} (table : Table M) (i : Fin M) (n : Nat)
    (hsmall : ∀ depth < n, 2^depth*table.weights i < table.denominator) :
    table.labelCost i < (n:ℝ)*table.probability i+2/(2:ℝ)^n := by
  have hs := table.labelTerm_summable i
  have ht : Summable (fun depth => table.labelTerm (depth+n) i) :=
    hs.comp_injective (fun a b h => Nat.add_right_cancel h)
  have hg : Summable (fun depth : Nat => (1:ℝ)/(2:ℝ)^(depth+n)) := by
    convert summable_geometric_two.mul_left (1/(2:ℝ)^n) using 1
    funext depth
    simp only [div_pow,one_pow,pow_add]
    ring
  have hstrict : (∑' depth, table.labelTerm (depth+n) i) < ∑' depth : Nat, (1:ℝ)/(2:ℝ)^(depth+n) := by
    exact Summable.tsum_lt_tsum (i := 0) (fun depth => (table.labelTerm_bound (depth+n) i).le)
      (by simpa only [Nat.zero_add] using table.labelTerm_bound n i) ht hg
  have hgeo : (∑' depth : Nat, (1:ℝ)/(2:ℝ)^(depth+n)) = 2/(2:ℝ)^n := by
    calc
      _ = ∑' depth : Nat, (1/(2:ℝ)^n)*((1:ℝ)/2)^depth := by
        congr 1
        funext depth
        simp only [div_pow,one_pow,pow_add]
        ring
      _ = _ := by rw [summable_geometric_two.tsum_mul_left,tsum_geometric_two]; ring
  unfold Table.labelCost
  rw [← Summable.sum_add_tsum_nat_add n hs]
  have he : (∑ depth ∈ Finset.range n, table.labelTerm depth i) = (n:ℝ)*table.probability i := by
    calc
      _ = ∑ _depth ∈ Finset.range n, table.probability i := by
        apply Finset.sum_congr rfl
        intro depth hd
        exact table.labelTerm_early depth i (hsmall depth (Finset.mem_range.mp hd))
      _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [he]
  rw [hgeo] at hstrict
  linarith

theorem Table.labelCost_entropy_lt {M : Nat} (table : Table M) (i : Fin M)
    (hw : 0 < table.weights i) :
    table.labelCost i < -table.probability i*Real.log (table.probability i)/Real.log 2+
      2*table.probability i := by
  have hex : ∃ depth, table.denominator ≤ 2^depth*table.weights i := by
    refine ⟨table.denominator,?_⟩
    have hm : 2^table.denominator ≤ 2^table.denominator*table.weights i := by
      calc
        _ = 2^table.denominator*1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ hw
    exact Nat.lt_two_pow_self.le.trans hm
  let n := Nat.find hex
  have hsmall : ∀ depth < n, 2^depth*table.weights i < table.denominator :=
    fun depth hd => Nat.lt_of_not_ge (Nat.find_min hex hd)
  have hlo : table.denominator ≤ 2^n*table.weights i := Nat.find_spec hex
  have hn : 0 < n := by
    by_contra hn
    have hz : n = 0 := by omega
    rw [hz,Nat.pow_zero,Nat.one_mul] at hlo
    have := table.proper i
    omega
  have hpred := hsmall (n-1) (by omega)
  have hhi : 2^n*table.weights i ≤ 2*table.denominator := by
    rw [show n=(n-1)+1 by omega,Nat.pow_succ]
    nlinarith
  have hN : (0:ℝ)<table.denominator := by exact_mod_cast table.positive
  have hp : 0 < table.probability i := div_pos (by exact_mod_cast hw) hN
  have hx1 : 1 ≤ (2:ℝ)^n*table.probability i := by
    unfold Table.probability
    rw [← mul_div_assoc]
    apply (one_le_div hN).mpr
    exact_mod_cast hlo
  have hx2 : (2:ℝ)^n*table.probability i ≤ 2 := by
    unfold Table.probability
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hN).mpr
    exact_mod_cast hhi
  exact (table.labelCost_prefix_bound i n hsmall).trans_le (scaled_entropy_bound _ n hp hx1 hx2)

theorem Table.labelCost_zero {M : Nat} (table : Table M) (i : Fin M)
    (hw : table.weights i = 0) : table.labelCost i = 0 := by
  have he : ∀ depth, table.labelTerm depth i = 0 := by
    intro depth
    simp only [Table.labelTerm,Table.residue,hw,Nat.mul_zero,Nat.zero_mod,Nat.cast_zero,zero_div]
  simp only [Table.labelCost,he,tsum_zero]

theorem Table.labelCost_entropy_le {M : Nat} (table : Table M) (i : Fin M) :
    table.labelCost i ≤ -table.probability i*Real.log (table.probability i)/Real.log 2+
      2*table.probability i := by
  by_cases hw : table.weights i = 0
  · rw [table.labelCost_zero i hw]
    simp only [Table.probability,hw,Nat.cast_zero,zero_div,neg_zero,zero_mul,mul_zero,add_zero,le_refl]
  · exact (table.labelCost_entropy_lt i (Nat.pos_of_ne_zero hw)).le

theorem Table.labelTerm_sum {M : Nat} (table : Table M) (depth : Nat) :
    (∑ i, table.labelTerm depth i) = (table.active depth : ℝ)/(2:ℝ)^depth := by
  unfold Table.labelTerm
  rw [← Finset.sum_div,← Finset.sum_div]
  have hr : (∑ i, (table.residue depth i : ℝ)) = (table.denominator:ℝ)*(table.active depth:ℝ) := by
    exact_mod_cast table.residue_sum depth
  rw [hr]
  have hN : (table.denominator:ℝ) ≠ 0 := by exact_mod_cast table.positive.ne'
  field_simp

theorem Table.seriesCost_labels {M : Nat} (table : Table M) :
    table.seriesCost = ∑ i, table.labelCost i := by
  unfold Table.seriesCost Table.labelCost
  simp_rw [← table.labelTerm_sum]
  exact Summable.tsum_finsetSum (fun i _ => table.labelTerm_summable i)

theorem Table.probability_sum {M : Nat} (table : Table M) : ∑ i, table.probability i = 1 := by
  unfold Table.probability
  rw [← Finset.sum_div]
  have hn : ∑ i, (table.weights i:ℝ) = (table.denominator:ℝ) := by exact_mod_cast table.normalized
  rw [hn]
  exact div_self (by exact_mod_cast table.positive.ne')

/-- Shannon entropy of the exact normalized target, in bits. Zero weights
contribute zero; no positive lower cutoff on categories is imposed. -/
noncomputable def Table.entropy {M : Nat} (table : Table M) : ℝ :=
  ∑ i, -table.probability i*Real.log (table.probability i)/Real.log 2

theorem Table.seriesCost_entropy_upper {M : Nat} (table : Table M) :
    table.seriesCost < table.entropy+2 := by
  have hex : ∃ i, 0 < table.weights i := by
    by_contra h
    push Not at h
    have hz : ∀ i, table.weights i = 0 := fun i => Nat.eq_zero_of_le_zero (h i)
    have hn := table.normalized
    simp only [hz,Finset.sum_const_zero] at hn
    have := table.positive
    omega
  obtain ⟨i,hi⟩ := hex
  have hs := Finset.sum_lt_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin M))) =>
    table.labelCost_entropy_le j) ⟨i,Finset.mem_univ i,table.labelCost_entropy_lt i hi⟩
  rw [← table.seriesCost_labels] at hs
  have he : (∑ j, (-table.probability j*Real.log (table.probability j)/Real.log 2+
      2*table.probability j)) = table.entropy+2 := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,table.probability_sum,mul_one]
    rfl
  exact hs.trans_eq he

end Stochastic.CategoricalDigits
