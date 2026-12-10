-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.BitBernoulli
public import Stochastic.Numeric.IEEEUnitEncoding

@[expose] public section

/-! A checked native Float probability interface. All finite nonnegative
binary64 values at most one are accepted, and negative zero is normalized
to positive zero. Invalid probabilities fail before requesting entropy.
-/

namespace Stochastic.FloatBernoulli

open Numeric.IEEEUnit

def negativeZero : Float := Float.ofBits (UInt64.ofNat (2^63))

theorem bits_injective : Function.Injective Float.toBits := by
  intro a b h
  cases a with
  | ofModel a =>
    cases b with
    | ofModel b =>
      cases a with
      | mk abits ha =>
        cases b with
        | mk bbits hb =>
          change abits = bbits at h
          cases h
          rfl

theorem negativeZero_bits : negativeZero.toBits = UInt64.ofNat (2^63) := by decide

theorem negativeZero_decode : Numeric.rationalValue negativeZero = some 0 := by decide

def ofFloat (probability : Float) : Option Code :=
  let bits := probability.toBits.toNat
  if bits = 2^63 then some 0
  else if h : bits ≤ oneCode then some ⟨bits,by omega⟩ else none

theorem ofFloat_native (code : Code) : ofFloat (native code) = some code := by
  have hb : code.val < UInt64.size := by
    have := code.isLt
    change code.val < 4607182418800017408+1 at this
    change code.val < 2^64
    omega
  have hneg : code.val ≠ 2^63 := by
    have := code.isLt
    change code.val < 4607182418800017408+1 at this
    omega
  have hle : code.val ≤ oneCode := by have := code.isLt; omega
  simp only [ofFloat,native_bits,UInt64.toNat_ofNat_of_lt' hb,hneg,hle,↓reduceIte,↓reduceDIte]

theorem accepted (probability : Float) (code : Code) (h : ofFloat probability = some code) :
    probability.isFinite = true ∧ Numeric.IEEE.real probability = (value code : ℝ) := by
  unfold ofFloat at h
  dsimp only at h
  split at h
  · rename_i hnegative
    have hc : code = 0 := (Option.some.inj h).symm
    subst code
    have hbits : probability.toBits = negativeZero.toBits := by
      rw [negativeZero_bits]
      apply UInt64.toNat_inj.mp
      simpa only [UInt64.toNat_ofNat_of_lt' (by decide : 2^63 < UInt64.size)] using hnegative
    have heq := bits_injective hbits
    rw [heq]
    refine ⟨Numeric.IEEE.finite_of_decode negativeZero_decode,?_⟩
    rw [Numeric.IEEE.real_of_decode negativeZero_decode]
    norm_num [value,ticks]
  · split at h
    · rename_i hbound
      have hc := Option.some.inj h
      have hbits : (native code).toBits = probability.toBits := by
        rw [native_bits,← hc]
        simp only [UInt64.ofNat_toNat]
      have heq := bits_injective hbits
      rw [← heq]
      exact ⟨finite code,real_value code⟩
    · cases h

theorem probability_law (probability : Float) (code : Code) (h : ofFloat probability = some code) :
    ((BitProgram.program (BitBernoulli.floatSampler code)).law true).toReal =
      Numeric.IEEE.real probability := by
  rw [BitBernoulli.float_true_probability,real_value,(accepted probability code h).2]

def executeFromSource (probability : Float) (readBytes : USize → IO ByteArray)
    (buffer : BitProgram.Buffer := {}) : IO ((Bool × Nat) × BitProgram.Buffer) := do
  match ofFloat probability with
  | none => throw (IO.userError "Bernoulli probability must be finite and between zero and one")
  | some code => BitProgram.executeFromSource (BitBernoulli.floatSampler code) readBytes buffer

def execute (probability : Float) (buffer : BitProgram.Buffer := {}) :
    IO ((Bool × Nat) × BitProgram.Buffer) := executeFromSource probability IO.getRandomBytes buffer

end Stochastic.FloatBernoulli
