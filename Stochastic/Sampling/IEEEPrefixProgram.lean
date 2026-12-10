-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.IEEEPrefixUniform
public import Stochastic.Sampling.BitExecution

@[expose] public section

set_option exponentiation.threshold 2048
set_option maxRecDepth 4096

/-! The entropy-efficient binary64 procedure as one fair-bit program.
Its deterministic interpreter is proved equal to the integer-cell sampler;
its probability and buffered-IO interpreters therefore share the same term.
-/

namespace Stochastic.IEEEPrefixProgram

open Numeric.IEEEUnit EntropyBits IEEEPrefixUniform
open MeasureTheory

def mantissa : BitProgram (Fin significands) 52 :=
  (BitProgram.read 52).map fun bits => ⟨number bits,number_lt bits⟩

def advance (output : Draw) : Draw := {output with used := output.used+1}

def sampler : (n : Nat) → BitProgram Draw (52+n)
  | 0 => mantissa.map fun fraction => ⟨0,fraction,52⟩
  | n+1 => .draw fun bit =>
      if bit then BitProgram.pad (by omega : 52 ≤ 52+n)
        (mantissa.map fun fraction => ⟨n+1,fraction,53⟩)
      else (sampler n).map advance

theorem run_mantissa (bits : Fin 52 → Bool) :
    BitProgram.run mantissa bits = (⟨number bits,number_lt bits⟩,52) := by
  rw [mantissa,BitProgram.run_map,BitProgram.run_read]

theorem run_sampler (n : Nat) (bits : Fin (52+n) → Bool) :
    BitProgram.run (sampler n) bits = (sample n bits,(sample n bits).used) := by
  induction n with
  | zero => simp only [sampler,BitProgram.run_map,run_mantissa,sample]
  | succ n ih =>
    simp only [sampler,BitProgram.run, sample]
    cases hb : bits 0 <;> simp only [Bool.false_eq_true,↓reduceIte]
    · rw [BitProgram.run_map,ih]
      simp only [advance,BitProgram.increment]
    · rw [BitProgram.run_pad,BitProgram.run_map,run_mantissa]
      have hbits : (fun i : Fin 52 => Fin.tail bits (Fin.castLE (by omega : 52 ≤ 52+n) i)) =
          firstBits (Fin.tail bits) := rfl
      rw [hbits]
      rfl

def output (draw : Draw) : Float := nativeFields draw.exponent draw.fraction.val

def uniform : BitProgram Float 1074 := (sampler 1022).map output

theorem run_uniform (source : EntropyVector.Words 17) :
    (BitProgram.fromWords uniform (by decide) source).1 = IEEEPrefixUniform.native source := by
  unfold BitProgram.fromWords uniform
  rw [BitProgram.run_map,run_sampler]
  unfold output IEEEPrefixUniform.native Numeric.IEEEUnit.native IEEEPrefixUniform.code
  let draw := sample 1022 (takeBits 1074 (by decide) source)
  change nativeFields draw.exponent draw.fraction.val =
    nativeFields ((draw.exponent*significands+draw.fraction.val)/significands)
      ((draw.exponent*significands+draw.fraction.val)%significands)
  rw [fields_code_div _ _ draw.fraction.isLt,fields_code_mod _ _ draw.fraction.isLt]

theorem run_uniform_result (source : EntropyVector.Words 17) :
    BitProgram.fromWords uniform (by decide) source =
      (IEEEPrefixUniform.native source,IEEEPrefixUniform.bitCost source) := by
  apply Prod.ext
  · exact run_uniform source
  · rw [BitProgram.fromWords,uniform,BitProgram.run_map,run_sampler]
    rfl

theorem fromWords_zero : BitProgram.fromWords uniform (by decide)
    (fun _ : Fin 17 => (0 : UInt64)) = (Float.ofBits 0,1074) := by
  rw [BitProgram.fromWords,uniform,BitProgram.run_map,EntropyBits.takeBits_zero,run_sampler,
    IEEEPrefixUniform.sample_false]
  with_unfolding_all rfl

/-- The buffered program's full Float law is the Lebesgue rounding
pushforward, without postulating a decoder law or ignoring subnormals. -/
theorem law : (BitProgram.program uniform).law.toMeasure =
    Probability.uniformUnit.measure.map IEEEUniform.roundDown := by
  have h := congrArg (fun law : PMF (Float × Nat) => law.map Prod.fst)
    (BitProgram.word_law (w := 17) uniform (by decide))
  simp only [PMF.map_comp,Function.comp_def] at h
  simp_rw [run_uniform] at h
  rw [BitProgram.program,Program.law_map,← h]
  exact IEEEPrefixUniform.law

def execute (buffer : BitProgram.Buffer := {}) : IO ((Float × Nat) × BitProgram.Buffer) :=
  BitProgram.execute uniform buffer

end Stochastic.IEEEPrefixProgram
