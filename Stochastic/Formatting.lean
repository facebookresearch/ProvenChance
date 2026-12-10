-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Init.Data.Float

@[expose] public section

/-! Decimal reporting without Lean's fixed six-place Float formatter. -/

namespace Stochastic

/-- Render `mantissa * 10^(-scale)` with 17 significant decimal digits, rounding
ties to even. Integer arithmetic avoids intermediate floating overflow or
underflow. Scientific notation keeps very small and large values readable. -/
def scientificDecimal (mantissa scale : Nat) (negative : Bool) : String :=
  if mantissa = 0 then if negative then "-0" else "0"
  else
    let count := (toString mantissa).length
    let divisor := 10 ^ (count - 17)
    let leading := mantissa / divisor
    let remainder := mantissa % divisor
    let rounded := if divisor < 2 * remainder ∨
        (divisor = 2 * remainder ∧ leading % 2 = 1) then leading + 1 else leading
    let carry := 10 ^ 17 ≤ rounded
    let significand := if carry then rounded / 10 else rounded
    let exponent : Int := (count : Int) - (scale : Int) - 1 + (if carry then 1 else 0)
    let digits := toString significand
    let fraction := String.ofList
      (((digits.drop 1).toString.toList.reverse.dropWhile (fun c => c == '0')).reverse)
    let decimal := (digits.take 1).toString ++ (if fraction.isEmpty then "" else "." ++ fraction)
    let signed := (if negative then "-" else "") ++ decimal
    if exponent = 0 then signed else signed ++ "e" ++ toString exponent

/-- Decode the IEEE binary64 representation to an exact terminating decimal,
then round its report to 17 significant digits. The statistical development
does not assume an arithmetic homomorphism for Float. -/
def formatFloat (value : Float) : String :=
  let word := value.toBits.toNat
  let negative := decide (2 ^ 63 ≤ word)
  let exponent := word / 2 ^ 52 % 2048
  let fraction := word % 2 ^ 52
  if exponent = 2047 then
    if fraction = 0 then if negative then "-Infinity" else "Infinity" else "NaN"
  else
    let significand := if exponent = 0 then fraction else 2 ^ 52 + fraction
    if 1075 ≤ exponent then
      scientificDecimal (significand * 2 ^ (exponent - 1075)) 0 negative
    else
      let scale := if exponent = 0 then 1074 else 1075 - exponent
      scientificDecimal (significand * 5 ^ scale) scale negative

end Stochastic
