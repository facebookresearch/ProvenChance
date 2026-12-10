-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.CompletionSignFamily

@[expose] public section

/-! The input coefficients of the native completion family are independent
even when the completed output words are only k-wise independent. Projection
of the complete source law proves the stronger input law without making an
independence assertion about the completed words. -/

namespace Stochastic.CompletionBaseBits

open scoped BigOperators

set_option maxHeartbeats 2000000

def bits {B k n t : Nat} (bound : B*(k+1) ≤ n*2)
    (sites : Fin t → Fin (B*(k+1))) (source : EntropyVector.Words n) : Fin t → Bool :=
  fun i => RademacherFamily.select (NativeCompletion.coefficients bound source (sites i))

theorem bits_law {B k n t : Nat} (bound : B*(k+1) ≤ n*2)
    (sites : Fin t → Fin (B*(k+1))) (distinct : Function.Injective sites) :
    (EntropyVector.seedProgram n).law.map (bits bound sites) =
      (Program.iid t Program.coin).law := by
  change (EntropyVector.seedProgram n).law.map
    (fun source i => RademacherFamily.select (NativeCompletion.coefficients bound source (sites i))) = _
  let projection : (Fin (B*(k+1)) → Fin BinaryGenerator.cardinal) →
      Fin t → Fin BinaryGenerator.cardinal := fun values i => values (sites i)
  have h := congrArg (fun law : PMF (Fin (B*(k+1)) → Fin BinaryGenerator.cardinal) =>
    law.map projection) (NativeCompletion.coefficients_law bound)
  have hp := FinitePolynomial.uniform_projection_law BinaryGenerator.cardinal_positive
    (⟨sites,distinct⟩ : Fin t ↪ Fin (B*(k+1)))
  have hwords : (EntropyVector.seedProgram n).law.map
      (fun source i => NativeCompletion.coefficients bound source (sites i)) =
        (FinitePolynomial.seedProgram BinaryGenerator.cardinal BinaryGenerator.cardinal_positive t).law := by
    simpa only [PMF.map_comp,Function.comp_def,projection] using h.trans hp
  have hb := congrArg (fun law : PMF (Fin t → Fin BinaryGenerator.cardinal) =>
    law.map (fun values i => RademacherFamily.select (values i))) hwords
  have href :
      (FinitePolynomial.seedProgram BinaryGenerator.cardinal BinaryGenerator.cardinal_positive t).law.map
        (fun values i => RademacherFamily.select (values i)) = (Program.iid t Program.coin).law := by
    rw [FinitePolynomial.seedProgram,← Program.law_map,Program.iid_map]
    ext value
    simp only [Program.law_iid_apply,Program.law_map,RademacherFamily.select_uniform]
  simpa only [PMF.map_comp,Function.comp_def] using hb.trans href

theorem weighted_moment {B k n t : Nat} (bound : B*(k+1) ≤ n*2)
    (sites : Fin t → Fin (B*(k+1))) (distinct : Function.Injective sites)
    (weights : Fin t → ℝ) (m : Nat) :
    (EntropyVector.seedProgram n).expect
      (fun source => (∑ i : Fin t, weights i*Rademacher.sign (bits bound sites source i))^m) =
        (Program.iid t Program.coin).expect (fun value => Rademacher.weightedSum weights value^m) := by
  change (EntropyVector.seedProgram n).expect
    (fun source => Rademacher.weightedSum weights (bits bound sites source)^m) = _
  rw [← Program.expect_map (EntropyVector.seedProgram n) (bits bound sites)
    (fun value => Rademacher.weightedSum weights value^m),Program.expect_eq_integral,
    Program.law_map,bits_law bound sites distinct,← Program.expect_eq_integral]

end Stochastic.CompletionBaseBits
