-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.CategoricalRational
public import Stochastic.Numeric.IEEE

@[expose] public section
namespace Stochastic.CategoricalDigits
open scoped BigOperators ENNReal

structure FloatWeights {M : Nat} (raw : Vector Float M) where
  rational : RationalWeights M
  decoded : ∀ i : Fin M, Numeric.rationalValue raw[i.val] = some rational.values[i.val]

def FloatWeights.prepare {M : Nat} (raw : Vector Float M) : Option (FloatWeights raw) :=
  let decoded := raw.map Numeric.rationalValue
  if hd : ∀ i : Fin M, decoded[i.val].isSome then
    let values := Vector.ofFn (fun i : Fin M => decoded[i.val].get (hd i))
    if hn : ∀ i : Fin M, 0 ≤ values[i.val] then
      if hp : 0 < ∑ i : Fin M, values[i.val] then
        some ⟨⟨values,hn,hp⟩,fun i => by
          rw [Vector.getElem_ofFn]
          change Numeric.rationalValue raw[i.val] = some (decoded[i.val].get (hd i))
          have he : Numeric.rationalValue raw[i.val] = decoded[i.val] := by
            simp only [decoded,Vector.getElem_map]
          rw [he]
          exact Option.eq_some_of_isSome (hd i)⟩
      else none
    else none
  else none

theorem FloatWeights.finite {M : Nat} {raw : Vector Float M} (data : FloatWeights raw) (i : Fin M) :
    raw[i.val].isFinite = true := Numeric.IEEE.finite_of_decode (data.decoded i)

theorem FloatWeights.real_value {M : Nat} {raw : Vector Float M} (data : FloatWeights raw) (i : Fin M) :
    Numeric.IEEE.real raw[i.val] = (data.rational.values[i.val]:ℝ) :=
  Numeric.IEEE.real_of_decode (data.decoded i)

theorem FloatWeights.normalized_probability {M : Nat} {raw : Vector Float M}
    (data : FloatWeights raw) (i : Fin M) :
    data.rational.normalized.probability i =
      Numeric.IEEE.real raw[i.val]/(∑ j : Fin M, Numeric.IEEE.real raw[j.val]) := by
  simp_rw [data.real_value]
  unfold Weights.probability
  have h := congrArg (fun q : ℚ => (q:ℝ)) (data.rational.normalized_probability i)
  simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_sum] using h

theorem FloatWeights.exact_law {M : Nat} {raw : Vector Float M} (data : FloatWeights raw) (i : Fin M) :
    FairBitStream.measure {bits | data.rational.normalized.outcome bits = some i} =
      ENNReal.ofReal (Numeric.IEEE.real raw[i.val]/(∑ j : Fin M, Numeric.IEEE.real raw[j.val])) := by
  rw [data.rational.normalized.outcome_some_measure,data.normalized_probability]

theorem FloatWeights.valid {M : Nat} {raw : Vector Float M} (data : FloatWeights raw) :
    (∀ i : Fin M, raw[i.val].isFinite = true) ∧
      (∀ i : Fin M, 0 ≤ Numeric.IEEE.real raw[i.val]) ∧
        0 < ∑ i : Fin M, Numeric.IEEE.real raw[i.val] := by
  refine ⟨data.finite,?_,?_⟩
  · intro i
    rw [data.real_value]
    exact_mod_cast data.rational.nonnegative i
  · simp_rw [data.real_value]
    exact_mod_cast data.rational.positive

theorem FloatWeights.decode_of_finite (x : Float) (h : x.isFinite = true) :
    Numeric.rationalValue x = some (Numeric.IEEE.observed x) := by
  rw [Numeric.IEEE.rationalValue_eq_model]
  exact FloatLib.Floats.Formats.BinaryInterchange.Model.Algebraic.toRat?_eq_some_of_toReal_eq
    ((Numeric.IEEE.finite_model x).trans h) (Numeric.IEEE.observed_cast x).symm

/-- Every finite, nonnegative vector with positive exact total is accepted,
including totals that overflow native Float addition and subnormal weights. -/
theorem FloatWeights.prepare_complete {M : Nat} (raw : Vector Float M)
    (hf : ∀ i : Fin M, raw[i.val].isFinite = true)
    (hn : ∀ i : Fin M, 0 ≤ Numeric.IEEE.real raw[i.val])
    (hp : 0 < ∑ i : Fin M, Numeric.IEEE.real raw[i.val]) :
    ∃ data, FloatWeights.prepare raw = some data := by
  have hd : ∀ i : Fin M, (raw.map Numeric.rationalValue)[i.val].isSome := by
    intro i
    rw [Vector.getElem_map,decode_of_finite _ (hf i)]
    rfl
  let values := Vector.ofFn (fun i : Fin M =>
    (raw.map Numeric.rationalValue)[i.val].get (hd i))
  have hv : ∀ i : Fin M, (values[i.val]:ℝ) = Numeric.IEEE.real raw[i.val] := by
    intro i
    simp only [values,Vector.getElem_ofFn]
    have he : (raw.map Numeric.rationalValue)[i.val] = some (Numeric.IEEE.observed raw[i.val]) := by
      rw [Vector.getElem_map,decode_of_finite _ (hf i)]
    rw [Option.get_of_eq_some _ he,Numeric.IEEE.observed_cast]
  have hnonneg : ∀ i : Fin M, 0 ≤ values[i.val] := by
    intro i
    have h := hn i
    rw [← hv i] at h
    exact_mod_cast h
  have hpositive : 0 < ∑ i : Fin M, values[i.val] := by
    have h := hp
    simp_rw [← hv] at h
    exact_mod_cast h
  unfold FloatWeights.prepare
  simp only [dite_eq_left hd]
  rw [dite_eq_left hnonneg,dite_eq_left hpositive]
  exact ⟨_,rfl⟩

end Stochastic.CategoricalDigits
