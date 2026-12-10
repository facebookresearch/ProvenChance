-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.GaussianSmoothing.ChosenSource
@[expose] public section
namespace Stochastic.PixelSmoothing

/-- Clamp to the eight-bit range after nearest-integer quantization, with
half-integer ties rounded upwards. The arithmetic is exact rational arithmetic. -/
def quantize (value : ℚ) : UInt8 :=
  UInt8.ofNat (min 255 (Int.floor (value+1/2)).toNat)

def roundByte (value : Float) : UInt8 :=
  if value.isFinite then quantize (Numeric.IEEE.observed value) else 0

def observe {n : Nat} (values : Fin n → Float) : Fin n → UInt8 := fun i => roundByte (values i)

def classifier {n classes : Nat} (model : (Fin n → UInt8) → Fin classes) :
    (Fin n → Float) → Fin classes := fun values => model (observe values)

def center {n : Nat} (pixels : Fin n → UInt8) : Fin n → ℚ := fun i => (pixels i).toNat

theorem quantize_value (value : ℚ) : (quantize value).toNat=min 255 (Int.floor (value+1/2)).toNat := by
  unfold quantize
  apply UInt8.toNat_ofNat_of_lt'
  exact (min_le_left _ _).trans_lt (by decide)

theorem quantize_pixel (pixel : UInt8) : quantize (pixel.toNat : ℚ)=pixel := by
  have floor : Int.floor ((pixel.toNat : ℚ)+1/2)=(pixel.toNat : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num
  have bounded : pixel.toNat≤255 := by have h := pixel.toNat_lt_size; change pixel.toNat<256 at h; omega
  unfold quantize
  rw [floor,Int.toNat_natCast,min_eq_right bounded,UInt8.ofNat_toNat]

theorem center_range {n : Nat} (pixels : Fin n → UInt8) (i : Fin n) : 0≤center pixels i ∧ center pixels i≤255 := by
  unfold center
  constructor
  · positivity
  · have h := (pixels i).toNat_lt_size
    change (pixels i).toNat<256 at h
    exact_mod_cast (show (pixels i).toNat≤255 by omega)

end Stochastic.PixelSmoothing
