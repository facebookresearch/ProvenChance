-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.Uniform

@[expose] public section

/-! A bounded binary search for dyadic sampling cells. Its invariant tracks
a true lower probe and a false upper probe. The excess interval width halves
at each step, giving a checked adjacent pair after a fixed number of probes. -/

namespace Stochastic.ThresholdSearch

structure Bounds where
  lower : Nat
  upper : Nat
  deriving Repr, DecidableEq

def step (probe : Nat → Bool) (bounds : Bounds) : Bounds :=
  let mid := (bounds.lower+bounds.upper)/2
  if probe mid then ⟨mid,bounds.upper⟩ else ⟨bounds.lower,mid⟩

def search (probe : Nat → Bool) : Nat → Bounds → Bounds
  | 0, bounds => bounds
  | fuel+1, bounds => search probe fuel (step probe bounds)

structure Bracket (probe : Nat → Bool) (bounds : Bounds) : Prop where
  ordered : bounds.lower < bounds.upper
  lower_true : probe bounds.lower = true
  upper_false : probe bounds.upper = false

theorem step_bracket (probe : Nat → Bool) (bounds : Bounds) (h : Bracket probe bounds) :
    Bracket probe (step probe bounds) := by
  have ho := h.ordered
  have hlo : bounds.lower ≤ (bounds.lower+bounds.upper)/2 := by omega
  have hhi : (bounds.lower+bounds.upper)/2 < bounds.upper := by omega
  cases hm : probe ((bounds.lower+bounds.upper)/2)
  · simp only [step, hm, Bool.false_eq_true, ↓reduceIte]
    have hn : (bounds.lower+bounds.upper)/2 ≠ bounds.lower := by
      intro he
      rw [he,h.lower_true] at hm
      contradiction
    exact ⟨show bounds.lower < (bounds.lower+bounds.upper)/2 by omega,h.lower_true,hm⟩
  · simp only [step, hm, ↓reduceIte]
    exact ⟨hhi,hm,h.upper_false⟩

theorem search_bracket (probe : Nat → Bool) (fuel : Nat) (bounds : Bounds)
    (h : Bracket probe bounds) : Bracket probe (search probe fuel bounds) := by
  induction fuel generalizing bounds with
  | zero => exact h
  | succ fuel ih => exact ih (step probe bounds) (step_bracket probe bounds h)

def excess (bounds : Bounds) : Nat := bounds.upper-bounds.lower-1

theorem step_excess (probe : Nat → Bool) (bounds : Bounds) (h : bounds.lower < bounds.upper) :
    excess (step probe bounds) ≤ excess bounds/2 := by
  cases hm : probe ((bounds.lower+bounds.upper)/2) <;>
    simp [step, hm, excess] <;> omega

theorem search_excess (probe : Nat → Bool) (fuel : Nat) (bounds : Bounds)
    (h : Bracket probe bounds) : excess (search probe fuel bounds) ≤ excess bounds/2^fuel := by
  induction fuel generalizing bounds with
  | zero => simp only [search, pow_zero, Nat.div_one, le_refl]
  | succ fuel ih =>
      rw [search]
      apply (ih (step probe bounds) (step_bracket probe bounds h)).trans
      calc
        excess (step probe bounds)/2^fuel ≤ (excess bounds/2)/2^fuel :=
          Nat.div_le_div_right (step_excess probe bounds h.ordered)
        _ = excess bounds/2^(fuel+1) := by rw [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm 2]

theorem step_range (probe : Nat → Bool) (bounds : Bounds) (h : bounds.lower < bounds.upper) :
    bounds.lower ≤ (step probe bounds).lower ∧ (step probe bounds).upper ≤ bounds.upper := by
  cases hm : probe ((bounds.lower+bounds.upper)/2) <;>
    simp [step, hm] <;> omega

theorem search_range (probe : Nat → Bool) (fuel : Nat) (bounds : Bounds)
    (h : Bracket probe bounds) :
    bounds.lower ≤ (search probe fuel bounds).lower ∧ (search probe fuel bounds).upper ≤ bounds.upper := by
  induction fuel generalizing bounds with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ fuel ih =>
      have hstep := step_range probe bounds h.ordered
      have hrest := ih (step probe bounds) (step_bracket probe bounds h)
      exact ⟨hstep.1.trans hrest.1,hrest.2.trans hstep.2⟩

/-- Fixed-budget decoding has no fallback branch: its finite output bound is
derived from the search invariant. Its correctness needs enough search bits. -/
def decode (cells fuel : Nat) (probe : Nat → Bool) (hcells : 0 < cells)
    (hzero : probe 0 = true) (hend : probe cells = false) : Fin cells :=
  let bounds := search probe fuel ⟨0,cells⟩
  ⟨bounds.lower, (search_bracket probe fuel ⟨0,cells⟩ ⟨hcells,hzero,hend⟩).ordered.trans_le
    (search_range probe fuel ⟨0,cells⟩ ⟨hcells,hzero,hend⟩).2⟩

theorem decode_cell (cells fuel : Nat) (probe : Nat → Bool) (hcells : 0 < cells)
    (hzero : probe 0 = true) (hend : probe cells = false) (hbits : cells-1 < 2^fuel) :
    probe (decode cells fuel probe hcells hzero hend).val = true ∧
      probe ((decode cells fuel probe hcells hzero hend).val+1) = false := by
  have h := search_bracket probe fuel ⟨0,cells⟩ ⟨hcells,hzero,hend⟩
  have hex := search_excess probe fuel ⟨0,cells⟩ ⟨hcells,hzero,hend⟩
  have he : (search probe fuel ⟨0,cells⟩).upper = (search probe fuel ⟨0,cells⟩).lower+1 := by
    simp only [excess, Nat.sub_zero, Nat.div_eq_of_lt hbits] at hex
    have ho := h.ordered
    omega
  exact ⟨h.lower_true, he ▸ h.upper_false⟩

theorem search_congr (left right : Nat → Bool) (h : ∀ i, left i = right i)
    (fuel : Nat) (bounds : Bounds) : search left fuel bounds = search right fuel bounds := by
  have he : left = right := funext h
  rw [he]

end Stochastic.ThresholdSearch
