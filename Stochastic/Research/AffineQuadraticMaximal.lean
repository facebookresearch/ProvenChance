-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Research.QuadraticCharacter
@[expose] public section

namespace Stochastic.AffineQuadraticCharacter
open CyclicMax RademacherMenshov
open scoped BigOperators
variable (p : Nat) [Fact p.Prime]

noncomputable def path : Nat → ℝ := fun j => character p (j : ZMod p)
noncomputable def mean : ℝ := (∑ x : ZMod p,data p x)/(p : ℝ)
noncomputable def variance : ℝ := (∑ x : ZMod p,(data p x-mean p)^2)/(p : ℝ)
noncomputable def affine (a b : ZMod p) : Nat → ℝ := fun j => data p (a*(j : ZMod p)+b)-mean p
noncomputable def maximalSquare (x : Nat → ℝ) (n : Nat) : ℝ :=
  (Finset.range (n+1)).sup' (by simp) (fun k => (prefixSum x k)^2)

theorem prefix_square_le_maximal (x : Nat → ℝ) (n k : Nat) (bound : k≤n) :
    (prefixSum x k)^2≤maximalSquare x n :=
  Finset.le_sup' (fun k => (prefixSum x k)^2) (Finset.mem_range.mpr (by omega))

theorem maximalSquare_nonnegative (x : Nat → ℝ) (n : Nat) : 0≤maximalSquare x n := by
  have h := prefix_square_le_maximal x n 0 (Nat.zero_le n)
  simpa only [prefixSum,blockSum,Finset.range_zero,Finset.sum_empty,zero_pow (by decide : 2≠0)] using h

theorem mean_eq (odd : p≠2) : mean p=1/2 := data_mean p odd

theorem variance_eq (odd : p≠2) : variance p=((p : ℝ)-1)/(4*(p : ℝ)) := data_variance p odd

theorem affine_prefix (odd : p≠2) {a : ZMod p} (nonzero : a≠0) (b : ZMod p) (k : Nat) :
    prefixSum (affine p a b) k=character p a/2*blockSum (path p) (b/a).val k := by
  unfold prefixSum blockSum affine path
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Nat.zero_add,mean_eq p odd,data,Nat.cast_add,ZMod.natCast_zmod_val]
  have same : a*((b/a)+(j : ZMod p))=a*(j : ZMod p)+b := by
    field_simp
    ring
  rw [← same,character_mul]
  ring

theorem affine_prefix_square (odd : p≠2) {a : ZMod p} (nonzero : a≠0) (b : ZMod p) (k : Nat) :
    (prefixSum (affine p a b) k)^2=(blockSum (path p) (b/a).val k)^2/4 := by
  rw [affine_prefix p odd nonzero b k,mul_pow,div_pow,character_square p nonzero]
  ring

/-- Every nonzero affine slope and every offset preserve a large character
prefix, up to the exact factor arising from data scaling and cyclic rotation. -/
theorem affine_maximal_lower (odd : p≠2) {a : ZMod p} (nonzero : a≠0) (b : ZMod p)
    (t : Nat) (bound : t≤p) :
    (prefixSum (path p) t)^2/16≤maximalSquare (affine p a b) p := by
  have periodic : ∀ i,path p (i+p)=path p i := character_period p
  have zero : prefixSum (path p) p=0 := by
    simpa only [prefixSum,blockSum,path,Nat.zero_add] using character_range_sum p odd
  obtain ⟨k,hk,large⟩ := rotation_lower (path p) p periodic zero (b/a).val t (ZMod.val_lt _) bound
  have upper := prefix_square_le_maximal (affine p a b) p k hk
  rw [affine_prefix_square p odd nonzero b k] at upper
  have nonnegative := abs_nonneg (prefixSum (path p) t)
  have other := abs_nonneg (blockSum (path p) (b/a).val k)
  have first : |prefixSum (path p) t|^2=(prefixSum (path p) t)^2 := sq_abs _
  have second : |blockSum (path p) (b/a).val k|^2=(blockSum (path p) (b/a).val k)^2 := sq_abs _
  nlinarith

noncomputable def seedAverage : ℝ :=
  (∑ a : ZMod p,∑ b : ZMod p,maximalSquare (affine p a b) p)/((p : ℝ)*(p : ℝ))

/-- The complete uniform affine seed average retains the large character
prefix. The zero slope contributes a nonnegative term and is not conditioned away. -/
theorem seed_average_lower (odd : p≠2) (t : Nat) (bound : t≤p) :
    ((p : ℝ)-1)/(p : ℝ)*(prefixSum (path p) t)^2/16≤seedAverage p := by
  let lower : ℝ := (prefixSum (path p) t)^2/16
  have pointwise : ∀ a b : ZMod p,lower-(if a=0 then lower else 0)≤maximalSquare (affine p a b) p := by
    intro a b
    by_cases zero : a=0
    · simp only [ite_eq_left zero,sub_self]
      exact maximalSquare_nonnegative _ _
    · simp only [ite_eq_right zero,sub_zero]
      exact affine_maximal_lower p odd zero b t bound
  have sum_bound := Finset.sum_le_sum (fun a (_ : a∈Finset.univ) =>
    Finset.sum_le_sum (fun b (_ : b∈Finset.univ) => pointwise a b))
  have lower_sum : (∑ a : ZMod p,∑ b : ZMod p,(lower-(if a=0 then lower else 0)))=
      ((p : ℝ)-1)*(p : ℝ)*lower := by
    simp [Finset.sum_sub_distrib]
    ring
  rw [lower_sum] at sum_bound
  have positive : 0<(p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have h := div_le_div_of_nonneg_right sum_bound (mul_nonneg (le_of_lt positive) (le_of_lt positive))
  change ((p : ℝ)-1)/(p : ℝ)*(prefixSum (path p) t)^2/16≤
    (∑ a : ZMod p,∑ b : ZMod p,maximalSquare (affine p a b) p)/((p : ℝ)*(p : ℝ))
  convert h using 1
  unfold lower
  field_simp

end Stochastic.AffineQuadraticCharacter
