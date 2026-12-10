-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Window.BinaryAddress
public import Stochastic.Watermark.Window.FullCache
@[expose] public section
namespace Stochastic.WatermarkWindow
open scoped ENNReal

/-- Actual distinct address tuples under the executable whole-word source.
Every bound is checked before the finite-horizon generator starts. -/
theorem binary_tuples {n C H : Nat} (addressLimit : C+H≤BinaryGenerator.cardinal)
    (queryLimit : H≤n*2) (coefficientLimit : n*2≤BinaryGenerator.cardinal)
    (t : Nat) (points : Fin t → Fin C ⊕ Fin H) (distinct : Function.Injective points) (limit : t≤H) :
    (EntropyVector.seedProgram n).law.map (fun seed i => restricted (@binaryKey n C seed) (points i))=
      (FinitePolynomial.seedProgram BinaryGenerator.cardinal BinaryGenerator.cardinal_positive t).law := by
  have law := BinaryGenerator.tuple_law (fun i => addressEmbedding addressLimit (points i))
    ((addressEmbedding addressLimit).injective.comp distinct) (limit.trans queryLimit) coefficientLimit
  simpa only [restricted_binaryKey addressLimit] using law

/-- A complete executed native-key reference has exactly the independent-word
model law, with no extra adaptive independence hypothesis. -/
theorem binary_global_output_law {n C : Nat} {Token : Type} (H window : Nat)
    (context : List Token → Fin C) (kernel : List Token → Fin BinaryGenerator.cardinal → Token)
    (addressLimit : C+H≤BinaryGenerator.cardinal) (queryLimit : H≤n*2)
    (coefficientLimit : n*2≤BinaryGenerator.cardinal) :
    (EntropyVector.seedProgram n).law.map (fun seed => globalOutput H window context kernel (@binaryKey n C seed))=
      modelOutput H window context kernel (uniformLaw BinaryGenerator.cardinal BinaryGenerator.cardinal_positive) := by
  apply global_output_law BinaryGenerator.cardinal_positive
  exact binary_tuples addressLimit queryLimit coefficientLimit

/-- The actual windowed binary polynomial-key generation law has all-event
error at most its actual evicted-context-repeat probability. -/
theorem binary_window_model_bound {n C : Nat} {Token : Type} (H window : Nat)
    (context : List Token → Fin C) (kernel : List Token → Fin BinaryGenerator.cardinal → Token)
    (addressLimit : C+H≤BinaryGenerator.cardinal) (queryLimit : H≤n*2)
    (coefficientLimit : n*2≤BinaryGenerator.cardinal) :
    LawApproximation
      ((EntropyVector.seedProgram n).law.map (fun seed => output H window context kernel (@binaryKey n C seed)))
      (modelOutput H window context kernel (uniformLaw BinaryGenerator.cardinal BinaryGenerator.cardinal_positive)) 1
      ((EntropyVector.seedProgram n).law.toOuterMeasure {seed | escape H window context kernel (@binaryKey n C seed)=true}) := by
  apply window_model_bound BinaryGenerator.cardinal_positive
  exact binary_tuples addressLimit queryLimit coefficientLimit

/-- Covering the complete generation horizon prevents escapes for every key
and every adaptive token history, including zero-length generation. -/
theorem escape_false_of_horizon {C : Nat} {Token Word : Type} (H window : Nat)
    (context : List Token → Fin C) (kernel : List Token → Word → Token)
    (key : Fin C ⊕ Nat → Word) (room : H≤window) : escape H window context kernel key=false := by
  apply full_cache_unescaped window context kernel key H 0 initial initial_complete rfl
  simpa only [initial,List.length_nil,Nat.zero_add] using room

/-- An admitted full-horizon cache has the exact independent-word model law;
no escape-probability assumption is needed. -/
theorem binary_full_window_law {n C : Nat} {Token : Type} (H window : Nat)
    (context : List Token → Fin C) (kernel : List Token → Fin BinaryGenerator.cardinal → Token)
    (addressLimit : C+H≤BinaryGenerator.cardinal) (queryLimit : H≤n*2)
    (coefficientLimit : n*2≤BinaryGenerator.cardinal) (room : H≤window) :
    (EntropyVector.seedProgram n).law.map (fun seed => output H window context kernel (@binaryKey n C seed))=
      modelOutput H window context kernel (uniformLaw BinaryGenerator.cardinal BinaryGenerator.cardinal_positive) := by
  have same : (fun seed => output H window context kernel (@binaryKey n C seed))=
      (fun seed => globalOutput H window context kernel (@binaryKey n C seed)) := by
    funext seed
    exact output_agreement H window context kernel (@binaryKey n C seed)
      (escape_false_of_horizon H window context kernel (@binaryKey n C seed) room)
  rw [same]
  exact binary_global_output_law H window context kernel addressLimit queryLimit coefficientLimit

end Stochastic.WatermarkWindow
