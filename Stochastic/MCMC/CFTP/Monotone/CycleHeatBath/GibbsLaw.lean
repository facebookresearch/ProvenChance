-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.Monotone.CycleHeatBath.Gibbs
public import Stochastic.MCMC.CFTP.GeneralUniqueness
@[expose] public section

namespace Stochastic.CFTP.Monotone.CycleHeatBath.Gibbs
open scoped ENNReal BigOperators

theorem choice_sum {n : Nat} (f : Fin (n * 30) → ℚ) :
    (∑ selected, f selected) = ∑ site : Fin n, ∑ ticket : Fin 30, f (choice site ticket) := by
  rw [← (finProdFinEquiv : Fin n × Fin 30 ≃ Fin (n * 30)).sum_comp f,
    Fintype.sum_prod_type]
  rfl

/-- Incoming unnormalized weight under the actual uniform site/ticket law. -/
def incomingWeight {n : Nat} (positive : 0 < n) (right : Configuration n) : ℚ :=
  ∑ selected : Fin (n * 30), (1 : ℚ) / (n * 30 : Nat) *
    ∑ left, if right = updates positive selected left then weight positive left else 0

theorem incomingWeight_eq {n : Nat} (size : 1 < n) (positive : 0 < n)
    (right : Configuration n) : incomingWeight positive right = weight positive right := by
  have site_sum (site : Fin n) :
      (∑ ticket : Fin 30, ∑ left : Configuration n,
        if right = update positive site ticket left then weight positive left else 0) =
        ∑ left, weight positive left * ticketCount positive site left right := by
    simp only [ticketCount, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    simp only [eq_comm]
  simp only [incomingWeight]
  rw [← Finset.mul_sum, choice_sum]
  simp only [updates_choice]
  simp_rw [site_sum, incoming_at_site size positive]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have nonzero : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  field_simp
  norm_num
  ring

/-- The Gibbs partition function is positive on every finite nonempty cycle. -/
def partition {n : Nat} (positive : 0 < n) : ℚ := ∑ state : Configuration n, weight positive state

theorem partition_positive {n : Nat} (positive : 0 < n) : 0 < partition positive := by
  apply Finset.sum_pos (fun state _ => weight_positive positive state)
  exact ⟨fun _ => false, Finset.mem_univ _⟩

noncomputable def rawWeights {n : Nat} (positive : 0 < n) : CategoricalDigits.RationalWeights (2^n) where
  values := Vector.ofFn (fun state => weight positive ((encoding n).symm state))
  nonnegative := by
    intro state
    simp only [Vector.getElem_ofFn]
    exact (weight_positive positive _).le
  positive := by
    simp only [Vector.getElem_ofFn]
    apply Finset.sum_pos (fun state _ => weight_positive positive _)
    exact ⟨⟨0, Nat.two_pow_pos n⟩, Finset.mem_univ _⟩

/-- Explicit Gibbs mass. The exponential-size vector belongs to the proof
model; it is not constructed by the native packed-state CFTP runner. -/
noncomputable def mass {n : Nat} (positive : 0 < n) : Speculative.Mass (2^n) :=
  Speculative.Mass.ofRational (rawWeights positive)

theorem mass_value {n : Nat} (positive : 0 < n) (state : Fin (2^n)) :
    (mass positive).values[state.val] =
      weight positive ((encoding n).symm state) / partition positive := by
  simp only [mass, Speculative.Mass.ofRational_value, rawWeights, Vector.getElem_ofFn]
  have reindex : (∑ state : Fin (2^n), weight positive ((encoding n).symm state)) =
      partition positive := by
    simpa only [partition, Equiv.symm_apply_apply] using
      ((encoding n).sum_comp (fun state => weight positive ((encoding n).symm state))).symm
  rw [reindex]

noncomputable def kernel {n : Nat} (positive : 0 < n) : Kernel (2^n) (n * 30) where
  choices := uniformMass (n * 30) (Nat.mul_pos positive (by decide))
  images := Vector.ofFn (fun selected => encode (encoding n) (updates positive selected))

theorem kernel_image {n : Nat} (positive : 0 < n) (selected : Fin (n * 30)) :
    (kernel positive).image selected = encode (encoding n) (updates positive selected) := by
  simp only [Kernel.image, kernel, Vector.getElem_ofFn]

theorem kernel_mapPMF {n : Nat} (positive : 0 < n) :
    (kernel positive).mapPMF =
      (uniformMass (n * 30) (Nat.mul_pos positive (by decide))).pmf.map
        (fun selected => encode (encoding n) (updates positive selected)) := by
  change (uniformMass (n * 30) (Nat.mul_pos positive (by decide))).pmf.map (kernel positive).image = _
  apply congrArg (uniformMass (n * 30) (Nat.mul_pos positive (by decide))).pmf.map
  funext selected
  exact kernel_image positive selected

theorem kernel_incoming {n : Nat} (size : 1 < n) (positive : 0 < n)
    (right : Configuration n) :
    (kernel positive).incoming (mass positive) (encoding n right) =
      (mass positive).values[(encoding n right).val] := by
  have represented (selected : Fin (n * 30)) (state : Fin (2^n)) :
      (encode (encoding n) (updates positive selected)).apply state =
        encoding n (updates positive selected ((encoding n).symm state)) := by
    simpa only [Equiv.apply_symm_apply] using
      encode_apply (encoding n) (updates positive selected) ((encoding n).symm state)
  have state_sum (selected : Fin (n * 30)) :
      (∑ state : Fin (2^n),
        if encoding n right = (encode (encoding n) (updates positive selected)).apply state
          then weight positive ((encoding n).symm state) / partition positive else 0) =
        (∑ left : Configuration n,
          if right = updates positive selected left then weight positive left else 0) / partition positive := by
    rw [← (encoding n).sum_comp (fun state =>
      if encoding n right = (encode (encoding n) (updates positive selected)).apply state
        then weight positive ((encoding n).symm state) / partition positive else 0)]
    simp only [represented, Equiv.symm_apply_apply, (encoding n).injective.eq_iff]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro left _
    split_ifs <;> simp
  have choices : (kernel positive).choices = uniformMass (n * 30) (Nat.mul_pos positive (by decide)) := rfl
  simp only [Kernel.incoming, kernel_image, choices,
    uniformMass_value, mass_value, Equiv.symm_apply_apply]
  simp_rw [state_sum]
  have normalized :
      (∑ selected : Fin (n * 30), (1 : ℚ) / (n * 30 : Nat) *
        ((∑ left : Configuration n,
          if right = updates positive selected left then weight positive left else 0) / partition positive)) =
        incomingWeight positive right / partition positive := by
    calc
      _ = ∑ selected : Fin (n * 30),
          ((1 : ℚ) / (n * 30 : Nat) * (∑ left : Configuration n,
            if right = updates positive selected left then weight positive left else 0)) / partition positive := by
        apply Finset.sum_congr rfl
        intro selected _
        ring
      _ = _ := by rw [← Finset.sum_div]; rfl
  rw [normalized, incomingWeight_eq size positive]

/-- Gibbs stationarity is derived from the local detailed-balance proof. -/
theorem stationary {n : Nat} (size : 1 < n) (positive : 0 < n) :
    Stationary
      ((uniformMass (n * 30) (Nat.mul_pos positive (by decide))).pmf.map
        (fun selected => encode (encoding n) (updates positive selected)))
      (mass positive).pmf := by
  have certificate : StationaryCertificate (kernel positive) (mass positive) :=
    ⟨fun output => by
      obtain ⟨right, equal⟩ := (encoding n).surjective output
      subst output
      exact kernel_incoming size positive right⟩
  rw [← kernel_mapPMF positive]
  exact certificate.sound

theorem coalescedLaw_eq_mass {n : Nat} (size : 1 < n) (positive : 0 < n) :
    coalescedLaw (Nat.two_pow_pos n)
      (fun selected => encode (encoding n) (updates positive selected))
      (uniformMass (n * 30) (Nat.mul_pos positive (by decide))).pmf
      (almostSureCoalescence positive) = (mass positive).pmf :=
  coalescedLaw_eq_stationary _ _ _ _ _ (stationary size positive)

/-- The actual unbounded packed-state CFTP output is exactly Gibbs. For
n ≥ 3 the bonds form the usual cycle with distinct neighbours. No stationary
distribution is an input to the executed sampler. -/
theorem exact_law {n : Nat} (size : 3 ≤ n) (positive : 0 < n) :
    FairBitStream.measure.map (fun bits =>
      (Monotone.unboundedBitOutput (uniformMass (n * 30) (Nat.mul_pos positive (by decide)))
        (packedUpdates positive) bits).map (packedEncoding n)) =
      ((mass positive).pmf.map some).toMeasure := by
  rw [stationary_law positive, coalescedLaw_eq_mass (by omega) positive]

end Stochastic.CFTP.Monotone.CycleHeatBath.Gibbs
