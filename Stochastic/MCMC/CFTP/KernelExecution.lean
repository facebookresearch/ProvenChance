-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.StationaryKernel
public import Stochastic.MCMC.CFTP.Bit
@[expose] public section

namespace Stochastic.CFTP
open scoped BigOperators ENNReal

/-- Exact noncoalescence mass of the stored finite shared-map family. -/
def Kernel.failureMass {N L : Nat} (kernel : Kernel N L) (positive : 0 < N) : ℚ :=
  ∑ choice : Fin L, if (kernel.image choice).collapse positive = none
    then kernel.choices.values[choice.val] else 0

theorem Kernel.failureMass_nonnegative {N L : Nat} (kernel : Kernel N L) (positive : 0 < N) :
    0 ≤ kernel.failureMass positive := by
  apply Finset.sum_nonneg
  intro choice _
  split_ifs
  · exact kernel.choices.nonnegative choice
  · exact le_rfl

theorem Kernel.failureMass_le_one {N L : Nat} (kernel : Kernel N L) (positive : 0 < N) :
    kernel.failureMass positive ≤ 1 := by
  rw [← kernel.choices.normalized]
  apply Finset.sum_le_sum
  intro choice _
  split_ifs
  · exact le_rfl
  · exact kernel.choices.nonnegative choice

theorem Kernel.noncoalescence_exact {N L : Nat} (kernel : Kernel N L) (positive : 0 < N) :
    noncoalescence positive kernel.mapPMF = ENNReal.ofReal (kernel.failureMass positive : ℝ) := by
  unfold noncoalescence Kernel.mapPMF
  rw [PMF.toOuterMeasure_map_apply]
  change kernel.choices.sparseLaw.pmf.toOuterMeasure
    {choice | (kernel.image choice).collapse positive = none} = _
  rw [SparseLaw.event_probability]
  rfl

def Kernel.bitSampler {N L : Nat} (kernel : Kernel N L) (positive : 0 < N)
    (fuel budget : Nat) : BitProgram (Option (Fin N)) (bitBudget fuel budget) :=
  cachedSampler positive kernel.image (kernel.choices.sampler fuel) budget (StateMap.identity N)

def Kernel.fromSource {N L : Nat} (kernel : Kernel N L) (positive : 0 < N)
    (fuel budget : Nat) (reader : USize → IO ByteArray) (buffer : BitProgram.Buffer := {}) :
    IO ((Option (Fin N) × Nat) × BitProgram.Buffer) :=
  BitProgram.executeFromSource (kernel.bitSampler positive fuel budget) reader buffer

/-- The actual cached DDG/early-stopping interpreter approximates its checked
stationary target with draw exhaustion plus noncoalescence error. The bound
is derived from actual finite-word semantics and exact stored rational data. -/
theorem Kernel.bitSampler_approximation {N L : Nat} (kernel : Kernel N L)
    (initial : Speculative.Mass N) (positive : 0 < N)
    (stationary : StationaryCertificate kernel initial) (fuel budget : Nat) :
    LawApproximation (BitProgram.program (kernel.bitSampler positive fuel budget)).law
      (initial.pmf.map some) 1
      ((budget : ENNReal)*ENNReal.ofReal (((L-1:Nat):ℝ)/2^fuel)+
        (ENNReal.ofReal (kernel.failureMass positive : ℝ))^budget) := by
  have ha := cachedSampler_approximation positive kernel.image (kernel.choices.sampler fuel)
    kernel.choices.pmf (ENNReal.ofReal (((L-1:Nat):ℝ)/2^fuel))
    (kernel.choices.sampler_approx fuel) budget (StateMap.identity N)
  have hb := runBudget_approximation positive kernel.mapPMF initial.pmf stationary.sound budget
  change LawApproximation (cachedLaw positive kernel.mapPMF budget (StateMap.identity N)) _ _ _ at hb
  have he := ha.trans hb
  rw [Kernel.noncoalescence_exact] at he
  simpa only [mul_one,one_mul,Kernel.bitSampler,cachedSamplerLaw,Kernel.mapPMF] using he

/-- Complete source and sampler state are retained; no entropy is consumed
when the transition budget is zero. -/
theorem Kernel.zero_budget {N L : Nat} (kernel : Kernel N L) (positive : 0 < N) (fuel : Nat) :
    kernel.bitSampler positive fuel 0 = BitProgram.pure none := rfl

end Stochastic.CFTP
