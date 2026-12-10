-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Expectation
public import FloatLib.Numerics.Quantization.Stochastic.Word

@[expose] public section

/-! The same finite uniform word law in ProvenChance and FloatLib, with exact transfer of every real observation to FloatLib's integer runtime. -/

namespace Stochastic.FloatLibEntropy

open MeasureTheory
open FloatLib.Numerics.Quantization.Stochastic
open scoped ENNReal

theorem word_law (n : Nat) (hn : 0 < n) :
    (uniformLaw n hn).toMeasure = wordLaw n hn := by
  classical
  apply Measure.ext_of_singleton
  intro a
  rw [PMF.toMeasure_apply_singleton (uniformLaw n hn) a (measurableSet_singleton a),uniformLaw_apply,
    wordLaw,Measure.map_apply (Measurable.of_discrete) (measurableSet_singleton a),
    entropyLaw,Measure.uniformOfFinset_apply]
  have hs : (Finset.range n).filter
      (fun e => e ∈ (fun j : Nat => (⟨j%n,Nat.mod_lt j hn⟩ : Fin n)) ⁻¹' {a}) = {a.val} := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_range,Set.mem_preimage,Set.mem_singleton_iff,
      Fin.ext_iff,Finset.mem_singleton]
    constructor
    · rintro ⟨he,ha⟩
      rw [Nat.mod_eq_of_lt he] at ha
      exact ha
    · intro he
      subst e
      exact ⟨a.isLt,Nat.mod_eq_of_lt a.isLt⟩
  rw [hs,Finset.card_singleton,Finset.card_range,Nat.cast_one,one_div]

theorem uniform_integral (n : Nat) (hn : 0 < n) (f : Nat → ℝ) :
    (Program.uniform n hn).expect (fun i => f i.val) = ∫ e, f e ∂entropyLaw n := by
  rw [Program.expect_eq_integral,Program.law_uniform,word_law,integral_wordLaw]

end Stochastic.FloatLibEntropy
