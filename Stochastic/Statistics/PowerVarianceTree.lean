-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Statistics.VarianceTree
public import Stochastic.Statistics.PowerInequalities

@[expose] public section

/-! A deterministic maximal envelope at every even power 2m ≥ 4.
No stochastic assumptions enter this tree construction or its pointwise
envelope. Variance weights determine the tree; they do not determine the path. -/

namespace Stochastic.PowerVarianceTree

open VarianceTree PowerInequalities RademacherMenshov

set_option maxHeartbeats 2000000

theorem endpoint_le (u v x : ℝ) :
    |x-u| ≤ |v-u|+endpointDistance u v x := by
  by_cases h : |x-u| ≤ |v-x|
  · rw [endpointDistance,min_eq_left h]
    exact le_add_of_nonneg_left (abs_nonneg _)
  · rw [endpointDistance,min_eq_right (le_of_not_ge h)]
    simpa only [abs_sub_comm x v,add_comm] using abs_sub_le x v u

theorem endpoint_refine_power (m : Nat) (hm : 2 ≤ m) (u v y x : ℝ) :
    (endpointDistance u v x)^(2*m) ≤
      parentCoefficient m*|y-u|^(2*m)+childCoefficient m*(endpointDistance u y x)^(2*m) := by
  have hpoint : endpointDistance u v x ≤ endpointDistance u v y+endpointDistance u y x := by
    simpa only [add_comm] using endpointDistance_refine u v y x
  have hpower := pow_le_pow_left₀ (endpointDistance_nonneg u v x) hpoint (2*m)
  have hweighted := weighted_even_power m hm (endpointDistance u v y) (endpointDistance u y x)
    (endpointDistance_nonneg u v y) (endpointDistance_nonneg u y x)
  have hnear : (endpointDistance u v y)^(2*m) ≤ |y-u|^(2*m) :=
    pow_le_pow_left₀ (endpointDistance_nonneg u v y) (min_le_left _ _) (2*m)
  exact (hpower.trans hweighted).trans (add_le_add
    (mul_le_mul_of_nonneg_left hnear (parentCoefficient_nonneg m)) le_rfl)

noncomputable def energy (m : Nat) {w : Nat → ℝ} {offset length : Nat}
    (tree : Tree w offset length) (path : Nat → ℝ) : ℝ :=
  match tree with
  | .leaf _ => 0
  | .node j _ _ _ _ left right =>
      |path (offset+j-1)-path offset|^(2*m)+
      |path (offset+length)-path (offset+j)|^(2*m)+
      childCoefficient m*(energy m left path+energy m right path)

theorem energy_nonneg (m : Nat) {w : Nat → ℝ} {offset length : Nat}
    (tree : Tree w offset length) (path : Nat → ℝ) : 0 ≤ energy m tree path := by
  induction tree with
  | leaf => simp [energy]
  | node j hj hjn hl hr left right ihleft ihright =>
    simp only [energy]
    exact add_nonneg (add_nonneg (by positivity) (by positivity))
      (mul_nonneg (childCoefficient_nonneg m) (add_nonneg ihleft ihright))

theorem prefix_power (m : Nat) (hm : 2 ≤ m) {w : Nat → ℝ} {offset length : Nat}
    (tree : Tree w offset length) (path : Nat → ℝ) (k : Nat) (hk : k ≤ length) :
    (endpointDistance (path offset) (path (offset+length)) (path (offset+k)))^(2*m) ≤
      parentCoefficient m*energy m tree path := by
  have hC := parentCoefficient_nonneg m
  have hq := childCoefficient_nonneg m
  induction tree generalizing k with
  | @leaf offset length hlen =>
    have h : k = 0 ∨ k = length := by omega
    rcases h with rfl | rfl <;> simp [endpointDistance,energy,show 2*m ≠ 0 by omega]
  | @node offset length j hj hjn hl hr left right ihleft ihright =>
    have hleftindex : offset+j-1 = offset+(j-1) := by omega
    have hrightindex : (offset+j)+(length-j) = offset+length := by omega
    have hlNonneg := energy_nonneg m left path
    have hrNonneg := energy_nonneg m right path
    by_cases hsmall : k ≤ j-1
    · have hchild := mul_le_mul_of_nonneg_left (ihleft k hsmall) hq
      have href := endpoint_refine_power m hm (path offset) (path (offset+length))
        (path (offset+(j-1))) (path (offset+k))
      rw [energy,hleftindex]
      calc
        _ ≤ parentCoefficient m*|path (offset+(j-1))-path offset|^(2*m)+
            childCoefficient m*(endpointDistance (path offset) (path (offset+(j-1))) (path (offset+k)))^(2*m) := href
        _ ≤ parentCoefficient m*|path (offset+(j-1))-path offset|^(2*m)+
            childCoefficient m*(parentCoefficient m*energy m left path) := add_le_add le_rfl hchild
        _ ≤ _ := by
          nlinarith [mul_nonneg hC (by positivity : 0 ≤ |path (offset+length)-path (offset+j)|^(2*m)),
            mul_nonneg hC (mul_nonneg hq hrNonneg)]
    · have htail : k-j ≤ length-j := by omega
      have hkindex : (offset+j)+(k-j) = offset+k := by omega
      have hchild := ihright (k-j) htail
      rw [hrightindex,hkindex] at hchild
      have hscaled := mul_le_mul_of_nonneg_left hchild hq
      have href := endpoint_refine_power m hm (path (offset+length)) (path offset)
        (path (offset+j)) (path (offset+k))
      rw [endpointDistance_symm (path (offset+length)) (path offset) (path (offset+k)),
        endpointDistance_symm (path (offset+length)) (path (offset+j)) (path (offset+k)),
        abs_sub_comm (path (offset+j)) (path (offset+length))] at href
      rw [energy]
      calc
        _ ≤ parentCoefficient m*|path (offset+length)-path (offset+j)|^(2*m)+
            childCoefficient m*(endpointDistance (path (offset+j)) (path (offset+length)) (path (offset+k)))^(2*m) := href
        _ ≤ parentCoefficient m*|path (offset+length)-path (offset+j)|^(2*m)+
            childCoefficient m*(parentCoefficient m*energy m right path) := add_le_add le_rfl hscaled
        _ ≤ _ := by
          nlinarith [mul_nonneg hC (by positivity : 0 ≤ |path (offset+j-1)-path offset|^(2*m)),
            mul_nonneg hC (mul_nonneg hq hlNonneg)]

theorem prefix_envelope (m : Nat) (hm : 2 ≤ m) {w : Nat → ℝ} {offset length : Nat}
    (tree : Tree w offset length) (path : Nat → ℝ) (k : Nat) (hk : k ≤ length) :
    |path (offset+k)-path offset|^(2*m) ≤
      parentCoefficient m*|path (offset+length)-path offset|^(2*m)+
      childCoefficient m*parentCoefficient m*energy m tree path := by
  have hnear := pow_le_pow_left₀ (abs_nonneg (path (offset+k)-path offset))
    (endpoint_le (path offset) (path (offset+length)) (path (offset+k))) (2*m)
  have hweighted := weighted_even_power m hm |path (offset+length)-path offset|
    (endpointDistance (path offset) (path (offset+length)) (path (offset+k)))
    (abs_nonneg _) (endpointDistance_nonneg _ _ _)
  have hchild := mul_le_mul_of_nonneg_left (prefix_power m hm tree path k hk)
    (childCoefficient_nonneg m)
  calc
    _ ≤ _ := hnear.trans hweighted
    _ ≤ _ := by simpa only [mul_assoc] using add_le_add le_rfl hchild

noncomputable def varianceEnergy (m : Nat) {w : Nat → ℝ} {offset length : Nat}
    (tree : Tree w offset length) : ℝ :=
  match tree with
  | .leaf _ => 0
  | .node j _ _ _ _ left right =>
      (blockSum w offset (j-1))^m+(blockSum w (offset+j) (length-j))^m+
      childCoefficient m*(varianceEnergy m left+varianceEnergy m right)

theorem varianceEnergy_le (m : Nat) (hm : 2 ≤ m) {w : Nat → ℝ} (hw : ∀ i, 0 ≤ w i)
    {offset length : Nat} (tree : Tree w offset length) :
    varianceEnergy m tree ≤ 2*(blockSum w offset length)^m := by
  induction tree with
  | @leaf offset length hlen =>
    simp only [varianceEnergy]
    exact mul_nonneg (by norm_num) (pow_nonneg (block_nonneg w hw offset length) m)
  | @node offset length j hj hjn hl hr left right ihleft ihright =>
    let V := blockSum w offset length
    let L := blockSum w offset (j-1)
    let R := blockSum w (offset+j) (length-j)
    have hL := block_nonneg w hw offset (j-1)
    have hR := block_nonneg w hw (offset+j) (length-j)
    have hV : 0 ≤ V := block_nonneg w hw offset length
    have hLp : L^m ≤ (V/2)^m := pow_le_pow_left₀ hL hl m
    have hRp : R^m ≤ (V/2)^m := pow_le_pow_left₀ hR hr m
    have hsum : L^m+R^m ≤ 2*(V/2)^m := by linarith
    have hchild := mul_le_mul_of_nonneg_left (add_le_add ihleft ihright)
      (childCoefficient_nonneg m)
    have hcoef := coefficient_bound m hm
    have hpow : (2 : ℝ)^m*(V/2)^m = V^m := by
      rw [← mul_pow]
      congr 1
      ring
    change L^m+R^m+childCoefficient m*(varianceEnergy m left+varianceEnergy m right) ≤ 2*V^m
    calc
      _ ≤ L^m+R^m+childCoefficient m*(2*L^m+2*R^m) := add_le_add le_rfl hchild
      _ = (1+2*childCoefficient m)*(L^m+R^m) := by ring
      _ ≤ (1+2*childCoefficient m)*(2*(V/2)^m) :=
        mul_le_mul_of_nonneg_left hsum (by nlinarith [childCoefficient_nonneg m])
      _ ≤ (2 : ℝ)^m*(2*(V/2)^m) := mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = _ := by nlinarith [hpow]

end Stochastic.PowerVarianceTree
