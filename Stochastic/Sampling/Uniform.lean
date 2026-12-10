-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Coupling
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Stochastic.UnitUniform

open MeasureTheory
open scoped ENNReal

/-- The floor quantizer is total; values outside the ideal support are harmless. -/
noncomputable def index (n : Nat) (hn : 0 < n) (x : ℝ) : Fin n :=
  ⟨Nat.floor ((n : ℝ) * x) % n, Nat.mod_lt _ hn⟩

@[fun_prop] theorem measurable_index (n : Nat) (hn : 0 < n) : Measurable (index n hn) := by
  exact (Measurable.of_discrete (f := fun k : Nat => (⟨k % n, Nat.mod_lt k hn⟩ : Fin n))).comp
    (Nat.measurable_floor.comp (measurable_const.mul measurable_id))

theorem floor_lt (n : Nat) (hn : 0 < n) (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    Nat.floor ((n : ℝ) * x) < n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  apply (Nat.floor_lt (mul_nonneg hnR.le hx.1)).mpr
  simpa only [mul_one] using mul_lt_mul_of_pos_left hx.2 hnR

noncomputable def cell {n : Nat} (i : Fin n) : Set ℝ :=
  Set.Ico ((i : ℝ) / (n : ℝ)) (((i : ℝ) + 1) / (n : ℝ))

theorem cell_subset (n : Nat) (hn : 0 < n) (i : Fin n) : cell i ⊆ Set.Ico (0 : ℝ) 1 := by
  intro x hx
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  refine ⟨(div_nonneg (Nat.cast_nonneg i.val) hnR.le).trans hx.1, hx.2.trans_le ?_⟩
  exact (div_le_one hnR).mpr hi

theorem preimage_cell (n : Nat) (hn : 0 < n) (i : Fin n) :
    (index n hn ⁻¹' {i}) ∩ Set.Ico (0 : ℝ) 1 = cell i := by
  ext x
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · rintro ⟨hindex, hx⟩
    have heq : Nat.floor ((n : ℝ) * x) = i.val := by
      have hval := congrArg Fin.val hindex
      simpa only [index, Nat.mod_eq_of_lt (floor_lt n hn x hx)] using hval
    have hb := (Nat.floor_eq_iff (mul_nonneg hnR.le hx.1)).mp heq
    exact ⟨(div_le_iff₀ hnR).mpr (by simpa [mul_comm] using hb.1),
      (lt_div_iff₀ hnR).mpr (by simpa [mul_comm] using hb.2)⟩
  · intro hx
    have hu := cell_subset n hn i hx
    have heq : Nat.floor ((n : ℝ) * x) = i.val :=
      (Nat.floor_eq_iff (mul_nonneg hnR.le hu.1)).mpr
        ⟨by simpa [mul_comm] using (div_le_iff₀ hnR).mp hx.1,
         by simpa [mul_comm] using (lt_div_iff₀ hnR).mp hx.2⟩
    refine ⟨?_, hu⟩
    apply Fin.ext
    change Nat.floor ((n : ℝ) * x) % n = i.val
    rw [heq, Nat.mod_eq_of_lt i.isLt]

/-- Each quantization cell has exactly mass `1/n`. -/
theorem index_mass (n : Nat) (hn : 0 < n) (i : Fin n) :
    Probability.uniformUnit.measure (index n hn ⁻¹' {i}) = (n : ENNReal)⁻¹ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Probability.uniformUnit, Measure.restrict_apply (by stoch_measurability),
    preimage_cell n hn i, cell, Real.volume_Ico]
  have heq : ((i : ℝ) + 1) / (n : ℝ) - (i : ℝ) / (n : ℝ) = (n : ℝ)⁻¹ := by ring
  rw [heq, ENNReal.ofReal_inv_of_pos hnR, ENNReal.ofReal_natCast]

/-- The floor quantizer has precisely the finite uniform sampling law. -/
theorem index_law (n : Nat) (hn : 0 < n) :
    Probability.uniformUnit.measure.map (index n hn) = (uniformLaw n hn).toMeasure := by
  apply Measure.ext_of_singleton
  intro i
  rw [Measure.map_apply (measurable_index n hn) (MeasurableSet.singleton i),
    index_mass, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton i), uniformLaw_apply]

def grid {n : Nat} (i : Fin n) : ℚ := (i.val : ℚ) / n

def implementation (n : Nat) (hn : 0 < n) : Program ℚ := (Program.uniform n hn).map grid

noncomputable def coupling (n : Nat) (hn : 0 < n) :
    Coupling Probability.uniformUnit (Probability.ofProgram (implementation n hn)) where
  joint := Probability.uniformUnit.map
    (fun x => (x, grid (index n hn x)))
    (measurable_id.prodMk
      ((Measurable.of_discrete (f := grid)).comp (measurable_index n hn)))
  fst := by
    rw [Probability.map_measure, Measure.map_map measurable_fst (by fun_prop)]
    exact Measure.map_id
  snd := by
    change (Probability.uniformUnit.measure.map (fun x => (x, grid (index n hn x)))).map
      Prod.snd = (implementation n hn).law.toMeasure
    rw [Measure.map_map measurable_snd (by stoch_measurability), implementation,
      Program.law_map, ← PMF.toMeasure_map grid _ (by stoch_measurability),
      Program.law_uniform, ← index_law n hn, Measure.map_map (by stoch_measurability)
        (measurable_index n hn)]
    rfl

theorem quantization_error (n : Nat) (hn : 0 < n) (x : ℝ)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) : |(grid (index n hn x) : ℝ) - x| ≤ (n : ℝ)⁻¹ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnonneg := mul_nonneg hnR.le hx.1
  have hlo := Nat.floor_le hnonneg
  have hhi := Nat.lt_floor_add_one ((n : ℝ) * x)
  have hg : (grid (index n hn x) : ℝ) = (Nat.floor ((n : ℝ) * x) : ℝ) / n := by
    simp [grid, index, Nat.mod_eq_of_lt (floor_lt n hn x hx)]
  rw [hg, abs_sub_comm, abs_of_nonneg]
  · rw [inv_eq_one_div]
    apply (le_div_iff₀ hnR).mpr
    rw [sub_mul, div_mul_cancel₀ _ hnR.ne']
    nlinarith
  · exact sub_nonneg.mpr ((div_le_iff₀ hnR).mpr (by simpa [mul_comm] using hlo))

noncomputable def request (n : Nat) (hn : 0 < n) : SamplingRequest ℝ ℚ :=
  ⟨Probability.uniformUnit, implementation n hn, coupling n hn⟩

/-- The coupling contract holds almost everywhere under its joint law. -/
theorem coupling_error (n : Nat) (hn : 0 < n) :
    ∀ᵐ xy ∂(coupling n hn).joint.measure, |(xy.2 : ℝ) - xy.1| ≤ (n : ℝ)⁻¹ := by
  change ∀ᵐ xy ∂Probability.uniformUnit.measure.map
    (fun x => (x, grid (index n hn x))), |(xy.2 : ℝ) - xy.1| ≤ (n : ℝ)⁻¹
  rw [ae_map_iff (by stoch_measurability) (by stoch_measurability)]
  exact (ae_restrict_mem measurableSet_Ico).mono (fun x hx => quantization_error n hn x hx)

end Stochastic.UnitUniform
