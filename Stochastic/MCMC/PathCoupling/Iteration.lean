-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.PathCoupling.Path
public import Stochastic.MCMC.PathCoupling.CoupledTransition
public import Stochastic.Sampling.Speculative.Correction
@[expose] public section
namespace Stochastic.FiniteCoupling
open scoped BigOperators

/-- An exact coupling between point masses retains both starting states. -/
def pointJoint {N : Nat} (a b : Fin N) : Joint (Speculative.Mass.pure a) (Speculative.Mass.pure b) where
  weight := fun x y => if x=a ∧ y=b then 1 else 0
  nonnegative := by intro x y; split_ifs <;> norm_num
  first := by
    intro x
    change (∑ y : Fin N, if x=a ∧ y=b then (1 : ℚ) else 0)=(Speculative.Mass.pure a).values[x.val]
    rw [Speculative.Mass.pure_value]
    by_cases hx : x=a
    · simp only [hx,true_and,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    · simp only [hx,false_and,ite_false,Finset.sum_const_zero]
  second := by
    intro y
    change (∑ x : Fin N, if x=a ∧ y=b then (1 : ℚ) else 0)=(Speculative.Mass.pure b).values[y.val]
    rw [Speculative.Mass.pure_value]
    by_cases hy : y=b
    · simp only [hy,and_true,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    · simp only [hy,and_false,ite_false,Finset.sum_const_zero]

theorem pointJoint_cost {N : Nat} (a b : Fin N) (distance : Fin N → Fin N → ℚ) :
    (pointJoint a b).cost distance=distance a b := by
  change (∑ x : Fin N, ∑ y : Fin N, (if x=a ∧ y=b then (1 : ℚ) else 0)*distance x y)=distance a b
  calc
    _ = ∑ x : Fin N, if x=a then distance x b else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x=a
      · simp only [hx,true_and,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      · simp only [hx,false_and,ite_false,zero_mul,Finset.sum_const_zero]
    _ = distance a b := by simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]

def coupledIterate {N : Nat} (rows : Fin N → Speculative.Mass N)
    (transitions : ∀ a b, Joint (rows a) (rows b)) :
    (n : Nat) → (a b : Fin N) → Joint (iterate rows n (Speculative.Mass.pure a)) (iterate rows n (Speculative.Mass.pure b))
  | 0,a,b => pointJoint a b
  | n+1,a,b => advance (coupledIterate rows transitions n a b) rows transitions

theorem coupledIterate_cost {N : Nat} (rows : Fin N → Speculative.Mass N)
    (transitions : ∀ a b, Joint (rows a) (rows b)) (distance : Fin N → Fin N → ℚ)
    (rate : ℚ) (nonnegative : 0 ≤ rate)
    (contract : ∀ a b, (transitions a b).cost distance ≤ rate*distance a b)
    (n : Nat) (a b : Fin N) :
    (coupledIterate rows transitions n a b).cost distance ≤ rate^n*distance a b := by
  induction n with
  | zero =>
    change (pointJoint a b).cost distance ≤ rate^0*distance a b
    rw [pointJoint_cost,pow_zero,one_mul]
  | succ n ih =>
    calc
      _ ≤ rate*(coupledIterate rows transitions n a b).cost distance := advance_contract _ rows transitions distance rate contract
      _ ≤ rate*(rate^n*distance a b) := mul_le_mul_of_nonneg_left ih nonnegative
      _ = rate^(n+1)*distance a b := by rw [pow_succ]; ring

/-- Certified edge-specific path couplings give exponential contraction of
all exact finite-kernel iterates, without a global random-map coupling. -/
theorem path_iteration_contraction {N : Nat} {rows : Fin N → Speculative.Mass N}
    {edge : Fin N → Fin N → Prop} {distance : Fin N → Fin N → ℚ} {rate : ℚ}
    (edgeCouplings : LocalCouplings rows edge distance rate)
    (self : ∀ a, distance a a = 0) (triangle : ∀ a b c, distance a c ≤ distance a b+distance b c)
    (paths : ∀ a b, Path edge a b) (shortest : ∀ a b, (paths a b).length distance=distance a b)
    (nonnegative : 0 ≤ rate) (n : Nat) (a b : Fin N) :
    (coupledIterate rows (fun x y => (paths x y).coupling edgeCouplings) n a b).cost distance ≤ rate^n*distance a b :=
  coupledIterate_cost rows _ distance rate nonnegative
    (global_path_contraction edgeCouplings self triangle paths shortest) n a b

end Stochastic.FiniteCoupling
