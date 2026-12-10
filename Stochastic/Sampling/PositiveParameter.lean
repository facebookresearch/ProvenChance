-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Numeric.IEEE
@[expose] public section

namespace Stochastic

/-- A validated positive rational parameter for an exponential rate or
continuous scale. Constructors reject nonpositive and nonfinite inputs. -/
structure PositiveParameter where
  value : ℚ
  positive : 0 < value

namespace PositiveParameter

def fromRational (q : ℚ) : Option PositiveParameter :=
  if h : 0 < q then some ⟨q,h⟩ else none

def fromFloat (x : Float) : Option PositiveParameter :=
  (Numeric.rationalValue x).bind fromRational

theorem rational_positive (q : ℚ) (hq : 0 < q) :
    fromRational q = some ⟨q,hq⟩ := by
  simp only [fromRational,dite_eq_left hq]

theorem rational_nonpositive (q : ℚ) (hq : q ≤ 0) : fromRational q = none := by
  simp only [fromRational,dite_eq_right (not_lt.mpr hq)]

theorem float_value (x : Float) (p : PositiveParameter) (h : fromFloat x = some p) :
    Numeric.rationalValue x = some p.value := by
  unfold fromFloat at h
  cases hd : Numeric.rationalValue x with
  | none => simp [hd] at h
  | some q =>
    simp only [hd,Option.bind_some,fromRational] at h
    split_ifs at h with hq
    have he := Option.some.inj h
    rw [← he]

theorem float_finite (x : Float) (p : PositiveParameter) (h : fromFloat x = some p) :
    x.isFinite = true := Numeric.IEEE.finite_of_decode (float_value x p h)

theorem float_real_positive (x : Float) (p : PositiveParameter) (h : fromFloat x = some p) :
    0 < Numeric.IEEE.real x := by
  rw [Numeric.IEEE.real_of_decode (float_value x p h)]
  exact_mod_cast p.positive

end PositiveParameter
end Stochastic
