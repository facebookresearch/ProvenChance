-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.Law
public import Stochastic.Sampling.Speculative.Law
@[expose] public section

namespace Stochastic.CFTP
open scoped BigOperators ENNReal

/-- A finite shared-map kernel stores its exact categorical choice law and
all images. Duplicate maps are permitted: their probability is added by map. -/
structure Kernel (N L : Nat) where
  choices : Speculative.Mass L
  images : Vector (StateMap N) L

def Kernel.image {N L : Nat} (kernel : Kernel N L) (choice : Fin L) : StateMap N :=
  kernel.images[choice.val]

noncomputable def Kernel.mapPMF {N L : Nat} (kernel : Kernel N L) : PMF (StateMap N) :=
  kernel.choices.pmf.map kernel.image

/-- Exact incoming mass under the declared one-step kernel. This executable
quantity uses rational arithmetic and the actual stored transition images. -/
def Kernel.incoming {N L : Nat} (kernel : Kernel N L)
    (initial : Speculative.Mass N) (output : Fin N) : ℚ :=
  ∑ choice : Fin L, kernel.choices.values[choice.val] *
    ∑ state : Fin N, if output = (kernel.image choice).apply state then initial.values[state.val] else 0

theorem Kernel.incoming_nonnegative {N L : Nat} (kernel : Kernel N L)
    (initial : Speculative.Mass N) (output : Fin N) : 0 ≤ kernel.incoming initial output := by
  apply Finset.sum_nonneg
  intro choice _
  apply mul_nonneg (kernel.choices.nonnegative choice)
  apply Finset.sum_nonneg
  intro state _
  split_ifs
  · exact initial.nonnegative state
  · exact le_rfl

theorem rational_sum_ofReal {M : Nat} (f : Fin M → ℚ)
    (nonnegative : ∀ i, 0 ≤ f i) :
    ENNReal.ofReal ((∑ i, f i : ℚ) : ℝ) = ∑ i, ENNReal.ofReal (f i : ℝ) := by
  rw [Rat.cast_sum]
  exact ENNReal.ofReal_sum_of_nonneg (fun i _ => by exact_mod_cast nonnegative i)

theorem rational_map_apply {N : Nat} (initial : Speculative.Mass N)
    (map : StateMap N) (output : Fin N) :
    (initial.pmf.map map.apply) output = ENNReal.ofReal
      ((∑ state : Fin N, if output = map.apply state then initial.values[state.val] else 0 : ℚ) : ℝ) := by
  classical
  let f : Fin N → ℚ := fun state => if output = map.apply state then initial.values[state.val] else 0
  have hn : ∀ state, 0 ≤ f state := by
    intro state
    dsimp only [f]
    split_ifs
    · exact initial.nonnegative state
    · exact le_rfl
  change _ = ENNReal.ofReal ((∑ state, f state : ℚ) : ℝ)
  rw [rational_sum_ofReal f hn,PMF.map_apply,tsum_fintype]
  apply Finset.sum_congr rfl
  intro state _
  by_cases h : output = map.apply state
  · simp only [f,ite_eq_left h,Speculative.Mass.pmf_apply]
  · simp only [f,ite_eq_right h,Rat.cast_zero,ENNReal.ofReal_zero]

theorem Kernel.randomApply_apply {N L : Nat} (kernel : Kernel N L)
    (initial : Speculative.Mass N) (output : Fin N) :
    (randomApply kernel.mapPMF initial.pmf) output = ENNReal.ofReal (kernel.incoming initial output : ℝ) := by
  let f : Fin L → ℚ := fun choice => kernel.choices.values[choice.val] *
    ∑ state : Fin N, if output = (kernel.image choice).apply state then initial.values[state.val] else 0
  have hn : ∀ choice, 0 ≤ f choice := by
    intro choice
    apply mul_nonneg (kernel.choices.nonnegative choice)
    apply Finset.sum_nonneg
    intro state _
    split_ifs
    · exact initial.nonnegative state
    · exact le_rfl
  change _ = ENNReal.ofReal ((∑ choice, f choice : ℚ) : ℝ)
  rw [rational_sum_ofReal f hn]
  unfold randomApply Kernel.mapPMF
  rw [PMF.bind_map,PMF.bind_apply,tsum_fintype]
  simp only [Function.comp_def,Speculative.Mass.pmf_apply,rational_map_apply]
  apply Finset.sum_congr rfl
  intro choice _
  dsimp only [f]
  rw [Rat.cast_mul]
  exact (ENNReal.ofReal_mul (by exact_mod_cast kernel.choices.nonnegative choice)).symm

/-- A successful check stores only equality proofs. Stationarity is derived
from the PMF semantics, not inserted as a premise about the output. -/
structure StationaryCertificate {N L : Nat} (kernel : Kernel N L)
    (initial : Speculative.Mass N) : Type where
  incoming_eq : ∀ output, kernel.incoming initial output = initial.values[output.val]

def Kernel.checkStationary {N L : Nat} (kernel : Kernel N L)
    (initial : Speculative.Mass N) : Option (StationaryCertificate kernel initial) :=
  if h : ∀ output, kernel.incoming initial output = initial.values[output.val] then some ⟨h⟩ else none

theorem StationaryCertificate.sound {N L : Nat} {kernel : Kernel N L}
    {initial : Speculative.Mass N} (certificate : StationaryCertificate kernel initial) :
    Stationary kernel.mapPMF initial.pmf := by
  apply PMF.ext
  intro output
  rw [Kernel.randomApply_apply,certificate.incoming_eq,Speculative.Mass.pmf_apply]

theorem Kernel.checkStationary_complete {N L : Nat} (kernel : Kernel N L)
    (initial : Speculative.Mass N) (certificate : StationaryCertificate kernel initial) :
    kernel.checkStationary initial = some certificate := by
  cases certificate with
  | mk h => simp only [Kernel.checkStationary,dite_eq_left h]

end Stochastic.CFTP
