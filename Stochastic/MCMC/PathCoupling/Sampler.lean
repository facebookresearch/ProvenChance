-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.PathCoupling.Joint
public import Stochastic.Sampling.BitMapLaw
public import Stochastic.Sampling.Speculative.CategoricalBounds
@[expose] public section
namespace Stochastic.FiniteCoupling
open scoped BigOperators ENNReal

def pairEquiv (A B : Nat) : Fin A × Fin B ≃ Fin (A*B) := finProdFinEquiv

/-- Flattening stores every pair mass exactly once and preserves total mass. -/
def Joint.mass {A B : Nat} {left : Speculative.Mass A} {right : Speculative.Mass B}
    (joint : Joint left right) : Speculative.Mass (A*B) where
  values := Vector.ofFn (fun i => joint.weight ((pairEquiv A B).symm i).1 ((pairEquiv A B).symm i).2)
  nonnegative := by
    intro i
    rw [Vector.getElem_ofFn]
    exact joint.nonnegative _ _
  normalized := by
    simp only [Vector.getElem_ofFn]
    change (∑ i : Fin (A*B), joint.weight ((pairEquiv A B).symm i).1 ((pairEquiv A B).symm i).2)=1
    rw [Equiv.sum_comp (pairEquiv A B).symm (fun pair : Fin A × Fin B => joint.weight pair.1 pair.2)]
    rw [Fintype.sum_prod_type]
    simp_rw [joint.first]
    exact left.normalized

/-- The exact coupling law is sampled by the actual cached DDG program.
Exhaustion remains explicit and both marginal bounds use the same word tape. -/
def Joint.sampler {A B : Nat} {left : Speculative.Mass A} {right : Speculative.Mass B}
    (joint : Joint left right) (fuel : Nat) : BitProgram (Option (Fin A × Fin B)) fuel :=
  (joint.mass.sampler fuel).map (Option.map (pairEquiv A B).symm)

noncomputable def Joint.pmf {A B : Nat} {left : Speculative.Mass A} {right : Speculative.Mass B}
    (joint : Joint left right) : PMF (Fin A × Fin B) := joint.mass.pmf.map (pairEquiv A B).symm

theorem Joint.sampler_approximation {A B : Nat} {left : Speculative.Mass A} {right : Speculative.Mass B}
    (joint : Joint left right) (fuel : Nat) :
    LawApproximation (BitProgram.program (joint.sampler fuel)).law (joint.pmf.map some) 1
      (ENNReal.ofReal (((A*B-1 : Nat) : ℝ)/2^fuel)) := by
  have h := joint.mass.sampler_approx fuel
  have hm := h.map (Option.map (pairEquiv A B).symm)
  have he : (joint.mass.pmf.map some).map (Option.map (pairEquiv A B).symm)=joint.pmf.map some := by
    rw [Joint.pmf,PMF.map_comp,PMF.map_comp]
    rfl
  rw [he] at hm
  unfold Joint.sampler
  rw [BitProgram.program_map_law]
  exact hm

end Stochastic.FiniteCoupling
