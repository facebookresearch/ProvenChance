-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.FiniteBernoulli
public import Stochastic.Statistics.RademacherMoments
@[expose] public section

namespace Stochastic.WatermarkRobust

def anyBit {K : Nat} (bits : Fin K → Bool) : Bool := decide (∃ i, bits i = true)

theorem anyBit_cons {K : Nat} (head : Bool) (tail : Fin K → Bool) :
    anyBit (Fin.cons head tail) = (head || anyBit tail) := by
  simp only [anyBit, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ,
    Bool.decide_or, Bool.decide_eq_true]

/-- Eight candidates are inspected, and the first marked one is selected.
When no candidate is marked, the first candidate is still returned. -/
def choose (bits : Fin 8 → Bool) : Fin 8 :=
  let marked := Finset.univ.filter (fun i => bits i = true)
  if present : marked.Nonempty then marked.min' present else 0

theorem choose_marked (bits : Fin 8 → Bool) : bits (choose bits) = anyBit bits := by
  unfold choose anyBit
  dsimp only
  split_ifs with present
  · have member := (Finset.mem_filter.mp (Finset.min'_mem _ present)).2
    have existence : ∃ i, bits i = true := ⟨_, member⟩
    simpa only [member] using (decide_eq_true existence).symm
  · have absent : ∀ i, bits i = false := by
      intro i
      cases value : bits i with
      | false => rfl
      | true => exact False.elim (present ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, value⟩⟩)
    simp [absent]

/-- The exact marking probability follows from the same finite fair-coin
program. This is not an assumed writer bias. -/
theorem anyBit_mean (K : Nat) :
    (Program.iid K Program.coin).expect (fun bits => FiniteBernoulli.realValue (anyBit bits)) =
      1 - (1/2 : ℝ)^K := by
  induction K with
  | zero => simp [Program.iid, anyBit, FiniteBernoulli.realValue]
  | succ K ih =>
      rw [Program.iid, Program.expect_bind, Rademacher.coin_expect]
      simp only [Program.expect_map, anyBit_cons, Bool.true_or, Bool.false_or,
        FiniteBernoulli.realValue, ↓reduceIte, Program.expect_const]
      change (1 + (Program.iid K Program.coin).expect
        (fun bits => FiniteBernoulli.realValue (anyBit bits))) / 2 = _
      rw [ih, pow_succ]
      ring

end Stochastic.WatermarkRobust
