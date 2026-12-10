-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Statistics.Menshov

@[expose] public section

/-! A variance-balanced interval tree. Its children leave a single summand
between them, so every integer prefix belongs to one child while each child's
variance is at most half its parent's. This avoids fourth moments of individual
summands in the limited-independence maximal inequality. -/

namespace Stochastic.VarianceTree

open RademacherMenshov
open scoped BigOperators

theorem block_nonneg (w : Nat → ℝ) (hw : ∀ i, 0 ≤ w i) (offset length : Nat) :
    0 ≤ blockSum w offset length :=
  Finset.sum_nonneg (fun i _ => hw (offset+i))

theorem balanced_pivot (w : Nat → ℝ) (hw : ∀ i, 0 ≤ w i)
    (offset length : Nat) (hlen : 2 ≤ length) :
    ∃ j : Nat, 1 ≤ j ∧ j ≤ length ∧
      blockSum w offset (j-1) ≤ blockSum w offset length / 2 ∧
      blockSum w (offset+j) (length-j) ≤ blockSum w offset length / 2 := by
  let V := blockSum w offset length
  have hV : 0 ≤ V := block_nonneg w hw offset length
  have hex : ∃ j : Nat, 1 ≤ j ∧ j ≤ length ∧ V/2 ≤ blockSum w offset j :=
    ⟨length, by omega, le_rfl, by dsimp [V]; linarith⟩
  let j := Nat.find hex
  have hj := Nat.find_spec hex
  have hleft : blockSum w offset (j-1) ≤ V/2 := by
    by_cases hfirst : j = 1
    · simp only [hfirst, Nat.sub_self, blockSum_zero]
      linarith
    · have hprev : 1 ≤ j-1 := by dsimp [j] at *; omega
      have hlt : j-1 < Nat.find hex := by dsimp [j] at *; omega
      have hnot := Nat.find_min hex hlt
      have hsmall : ¬ V/2 ≤ blockSum w offset (j-1) := by
        intro h
        exact hnot ⟨hprev, by dsimp [j] at *; omega, h⟩
      exact (lt_of_not_ge hsmall).le
  have hwhole : V = blockSum w offset j + blockSum w (offset+j) (length-j) := by
    dsimp [V]
    rw [← blockSum_add]
    congr 1
    dsimp [j] at *
    omega
  refine ⟨j, hj.1, hj.2.1, hleft, ?_⟩
  linarith [hj.2.2]

inductive Tree (w : Nat → ℝ) : Nat → Nat → Type where
  | leaf {offset length : Nat} (hlen : length ≤ 1) : Tree w offset length
  | node {offset length : Nat} (j : Nat) (hj : 1 ≤ j) (hjn : j ≤ length)
      (hleft : blockSum w offset (j-1) ≤ blockSum w offset length / 2)
      (hright : blockSum w (offset+j) (length-j) ≤ blockSum w offset length / 2)
      (left : Tree w offset (j-1)) (right : Tree w (offset+j) (length-j)) :
      Tree w offset length

theorem tree_nonempty (w : Nat → ℝ) (hw : ∀ i, 0 ≤ w i) (offset length : Nat) :
    Nonempty (Tree w offset length) := by
  induction length using Nat.strong_induction_on generalizing offset with
  | ind length ih =>
    by_cases hsmall : length ≤ 1
    · exact ⟨Tree.leaf hsmall⟩
    · obtain ⟨j, hj, hjn, hl, hr⟩ := balanced_pivot w hw offset length (by omega)
      obtain ⟨left⟩ := ih (j-1) (by omega) offset
      obtain ⟨right⟩ := ih (length-j) (by omega) (offset+j)
      exact ⟨Tree.node j hj hjn hl hr left right⟩

noncomputable def build (w : Nat → ℝ) (hw : ∀ i, 0 ≤ w i) (offset length : Nat) :
    Tree w offset length := Classical.choice (tree_nonempty w hw offset length)

def endpointDistance (u v x : ℝ) : ℝ := min |x-u| |v-x|

theorem endpointDistance_nonneg (u v x : ℝ) : 0 ≤ endpointDistance u v x :=
  le_min (abs_nonneg _) (abs_nonneg _)

theorem endpointDistance_symm (u v x : ℝ) :
    endpointDistance u v x = endpointDistance v u x := by
  simp only [endpointDistance, abs_sub_comm v x, abs_sub_comm x u, min_comm]

theorem endpointDistance_refine (u v y x : ℝ) :
    endpointDistance u v x ≤ endpointDistance u y x + endpointDistance u v y := by
  have hxyu : |x-u| ≤ |x-y| + |y-u| := abs_sub_le x y u
  have hxyv : |v-x| ≤ |x-y| + |v-y| := by
    calc
      |v-x| ≤ |v-y| + |y-x| := abs_sub_le v y x
      _ = |x-y| + |v-y| := by rw [abs_sub_comm y x, add_comm]
  by_cases hchild : |x-u| ≤ |y-x|
  · have hc : endpointDistance u y x = |x-u| := min_eq_left hchild
    rw [hc]
    change min |x-u| |v-x| ≤ _
    exact (min_le_left _ _).trans
      (le_add_of_nonneg_right (endpointDistance_nonneg u v y))
  · have hchild' : |y-x| ≤ |x-u| := (le_of_not_ge hchild)
    have hc : endpointDistance u y x = |y-x| := min_eq_right hchild'
    rw [hc]
    change min |x-u| |v-x| ≤ _
    by_cases hboundary : |y-u| ≤ |v-y|
    · have hb : endpointDistance u v y = |y-u| := min_eq_left hboundary
      rw [hb]
      simpa only [abs_sub_comm y x] using (min_le_left |x-u| |v-x|).trans hxyu
    · have hb : endpointDistance u v y = |v-y| := min_eq_right (le_of_not_ge hboundary)
      rw [hb]
      simpa only [abs_sub_comm y x] using (min_le_right |x-u| |v-x|).trans hxyv

theorem endpointDistance_fourth (u v x : ℝ) :
    (endpointDistance u v x)^4 ≤ (x-u)^2 * (v-x)^2 := by
  have hd := endpointDistance_nonneg u v x
  have hmul : (endpointDistance u v x)^2 ≤ |x-u| * |v-x| := by
    simpa only [endpointDistance, pow_two] using mul_le_mul (min_le_left |x-u| |v-x|)
      (min_le_right |x-u| |v-x|) hd (abs_nonneg _)
  have hsq := (sq_le_sq₀ (sq_nonneg (endpointDistance u v x))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))).mpr hmul
  simpa only [mul_pow, sq_abs, ← pow_mul] using hsq

theorem endpoint_square_le (u v x : ℝ) :
    (x-u)^2 ≤ 2*(endpointDistance u v x)^2 + 2*(v-u)^2 := by
  by_cases h : |x-u| ≤ |v-x|
  · rw [endpointDistance, min_eq_left h, sq_abs]
    nlinarith [sq_nonneg (x-u), sq_nonneg (v-u)]
  · rw [endpointDistance, min_eq_right (le_of_not_ge h), sq_abs]
    nlinarith [sq_nonneg ((v-x)+(v-u))]

theorem weighted_fourth (a b : ℝ) : (a+b)^4 ≤ 512*a^4 + (3/2)*b^4 := by
  have hsquare (s t : ℝ) : (s+t)^2 ≤ 8*s^2 + (8/7)*t^2 := by
    nlinarith [sq_nonneg (7*s-t)]
  have hfirst : ((a+b)^2)^2 ≤ (8*a^2 + (8/7)*b^2)^2 :=
    (sq_le_sq₀ (sq_nonneg _) (by positivity)).mpr (hsquare a b)
  have hsecond : (8*a^2 + (8/7)*b^2)^2 ≤ 512*a^4 + (512/343)*b^4 := by
    convert hsquare (8*a^2) ((8/7)*b^2) using 1
    ring
  have hlast : 512*a^4 + (512/343)*b^4 ≤ 512*a^4 + (3/2)*b^4 := by
    have hb : 0 ≤ b^4 := by positivity
    nlinarith
  calc
    (a+b)^4 = ((a+b)^2)^2 := by ring
    _ ≤ _ := hfirst
    _ ≤ _ := hsecond
    _ ≤ _ := hlast

theorem endpointDistance_refine_fourth (u v y x : ℝ) :
    (endpointDistance u v x)^4 ≤
      512*(y-u)^2*(v-y)^2 + (3/2)*(endpointDistance u y x)^4 := by
  have hpower : (endpointDistance u v x)^4 ≤
      (endpointDistance u v y + endpointDistance u y x)^4 := by
    gcongr
    · exact endpointDistance_nonneg u v x
    · simpa only [add_comm] using endpointDistance_refine u v y x
  have hbound := endpointDistance_fourth u v y
  have hweighted := weighted_fourth (endpointDistance u v y) (endpointDistance u y x)
  nlinarith

noncomputable def energy {w : Nat → ℝ} {offset length : Nat}
    (tree : Tree w offset length) (path : Nat → ℝ) : ℝ :=
  match tree with
  | .leaf _ => 0
  | .node j _ _ _ _ left right =>
      (path (offset+j-1)-path offset)^2 * (path (offset+length)-path (offset+j-1))^2 +
      (path (offset+length)-path (offset+j))^2 * (path (offset+j)-path offset)^2 +
      (3/2)*(energy left path + energy right path)

theorem energy_nonneg {w : Nat → ℝ} {offset length : Nat}
    (tree : Tree w offset length) (path : Nat → ℝ) : 0 ≤ energy tree path := by
  induction tree with
  | leaf => simp [energy]
  | node j hj hjn hl hr left right ihleft ihright =>
    simp only [energy]
    positivity

/-- Every integer prefix is bounded by the same tree energy, uniformly over
the deterministic path. The single-summand gap is essential to the recursion. -/
theorem prefix_fourth {w : Nat → ℝ} {offset length : Nat}
    (tree : Tree w offset length) (path : Nat → ℝ) (k : Nat) (hk : k ≤ length) :
    (endpointDistance (path offset) (path (offset+length)) (path (offset+k)))^4 ≤
      512 * energy tree path := by
  induction tree generalizing k with
  | @leaf offset length hlen =>
    have h : k = 0 ∨ k = length := by omega
    rcases h with rfl | rfl <;> simp [endpointDistance, energy]
  | @node offset length j hj hjn hl hr left right ihleft ihright =>
    have hleftindex : offset+j-1 = offset+(j-1) := by omega
    have hrightindex : (offset+j)+(length-j) = offset+length := by omega
    have hlNonneg := energy_nonneg left path
    have hrNonneg := energy_nonneg right path
    by_cases hsmall : k ≤ j-1
    · have hchild := ihleft k hsmall
      have href := endpointDistance_refine_fourth (path offset) (path (offset+length))
        (path (offset+(j-1))) (path (offset+k))
      simp only [energy, hleftindex]
      nlinarith [mul_nonneg (sq_nonneg (path (offset+length)-path (offset+j)))
        (sq_nonneg (path (offset+j)-path offset))]
    · have htail : k-j ≤ length-j := by omega
      have hkindex : (offset+j)+(k-j) = offset+k := by omega
      have hchild := ihright (k-j) htail
      rw [hrightindex, hkindex] at hchild
      have href := endpointDistance_refine_fourth (path (offset+length)) (path offset)
        (path (offset+j)) (path (offset+k))
      rw [endpointDistance_symm (path (offset+length)) (path offset) (path (offset+k)),
        endpointDistance_symm (path (offset+length)) (path (offset+j)) (path (offset+k))]
        at href
      simp only [energy]
      nlinarith [mul_nonneg (sq_nonneg (path (offset+j-1)-path offset))
        (sq_nonneg (path (offset+length)-path (offset+j-1)))]

theorem prefix_square_envelope {w : Nat → ℝ} {offset length : Nat}
    (tree : Tree w offset length) (path : Nat → ℝ) (k : Nat) (hk : k ≤ length) :
    (path (offset+k)-path offset)^2 ≤
      2*Real.sqrt (512*energy tree path) + 2*(path (offset+length)-path offset)^2 := by
  have hfourth := prefix_fourth tree path k hk
  have henergy : 0 ≤ 512*energy tree path :=
    mul_nonneg (by norm_num) (energy_nonneg tree path)
  have hsqrt := Real.sq_sqrt henergy
  have hdist : (endpointDistance (path offset) (path (offset+length)) (path (offset+k)))^2 ≤
      Real.sqrt (512*energy tree path) := by
    apply (sq_le_sq₀ (sq_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [hsqrt]
    simpa only [← pow_mul] using hfourth
  have hnear := endpoint_square_le (path offset) (path (offset+length)) (path (offset+k))
  linarith

noncomputable def varianceEnergy {w : Nat → ℝ} {offset length : Nat}
    (tree : Tree w offset length) : ℝ :=
  match tree with
  | .leaf _ => 0
  | .node j _ _ _ _ left right =>
      blockSum w offset (j-1) * blockSum w (offset+j-1) (length-(j-1)) +
      blockSum w offset j * blockSum w (offset+j) (length-j) +
      (3/2)*(varianceEnergy left + varianceEnergy right)

private theorem balanced_energy_bound (V L R C B Eleft Eright : ℝ)
    (hV : 0 ≤ V) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hLC : V = L+C) (hBR : V = B+R) (hhalfL : L ≤ V/2) (hhalfR : R ≤ V/2)
    (hEleft : Eleft ≤ 2*L^2) (hEright : Eright ≤ 2*R^2) :
    L*C+B*R+(3/2)*(Eleft+Eright) ≤ 2*V^2 := by
  have hc : C = V-L := by linarith
  have hb : B = V-R := by linarith
  rw [hc, hb]
  have hLsq := (sq_le_sq₀ hL (div_nonneg hV (by norm_num))).mpr hhalfL
  have hRsq := (sq_le_sq₀ hR (div_nonneg hV (by norm_num))).mpr hhalfR
  nlinarith [sq_nonneg (L-V/2), sq_nonneg (R-V/2)]

/-- The expected tree energy is at most twice the squared total variance.
The constant is independent of the depth and of variance imbalance. -/
theorem varianceEnergy_le {w : Nat → ℝ} (hw : ∀ i, 0 ≤ w i) {offset length : Nat}
    (tree : Tree w offset length) : varianceEnergy tree ≤ 2*(blockSum w offset length)^2 := by
  induction tree with
  | leaf => simp [varianceEnergy, sq_nonneg]
  | @node offset length j hj hjn hl hr left right ihleft ihright =>
    have hleftindex : offset+j-1 = offset+(j-1) := by omega
    have hLC : blockSum w offset length = blockSum w offset (j-1) +
        blockSum w (offset+j-1) (length-(j-1)) := by
      rw [hleftindex, ← blockSum_add]
      congr 1
      omega
    have hBR : blockSum w offset length = blockSum w offset j +
        blockSum w (offset+j) (length-j) := by
      rw [← blockSum_add]
      congr 1
      omega
    exact balanced_energy_bound _ _ _ _ _ _ _ (block_nonneg w hw _ _)
      (block_nonneg w hw _ _) (block_nonneg w hw _ _) hLC hBR hl hr ihleft ihright

end Stochastic.VarianceTree
