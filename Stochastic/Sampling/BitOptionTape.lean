-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.BitBufferRefinement

@[expose] public section
namespace Stochastic.BitProgram

def optionWordTape (source : Nat → UInt64) : StateT Nat Option UInt64 :=
  fun index => some (source index,index+1)

/-- This instantiates the actual buffered reader with a stateful word source.
Option supports the same least-fixed-point unbounded driver used by IO. -/
def optionTapeBit (source : Nat → UInt64) : StateT Buffer (StateT Nat Option) Bool :=
  bufferedBit (optionWordTape source)

theorem optionTapeBit_lift (source : Nat → UInt64) (buffer : Buffer) (position : Nat) :
    optionTapeBit source buffer position=some (tapeBit source buffer position) := by
  unfold optionTapeBit tapeBit bufferedBit
  cases pop buffer <;> rfl

theorem interpret_optionTape_lift {α : Type} {n : Nat} (p : BitProgram α n)
    (source : Nat → UInt64) (buffer : Buffer) (position : Nat) :
    interpret (optionTapeBit source) p buffer position=
      some (interpret (tapeBit source) p buffer position) := by
  induction p generalizing buffer position with
  | pure value => rfl
  | @draw n next ih =>
    change (optionTapeBit source buffer position).bind
      (fun ((bit,nextBuffer),nextPosition) =>
        ((interpret (optionTapeBit source) (next bit)) nextBuffer nextPosition).bind
          (fun ((result,finalBuffer),finalPosition) => some ((increment result,finalBuffer),finalPosition))) = _
    rw [optionTapeBit_lift,Option.bind_some]
    rcases h : tapeBit source buffer position with ⟨⟨bit,nextBuffer⟩,nextPosition⟩
    dsimp only
    rw [ih]
    change _ = some (let first := tapeBit source buffer position
      let rest := interpret (tapeBit source) (next first.1.1) first.1.2 first.2
      ((increment rest.1.1,rest.1.2),rest.2))
    rw [h]
    dsimp only
    rcases interpret (tapeBit source) (next bit) nextBuffer nextPosition with
      ⟨⟨result,finalBuffer⟩,finalPosition⟩
    rfl

/-- All outputs, consumed bits, retained buffer fields and requested words
coincide with the deterministic buffered interpreter. -/
theorem interpret_optionTape {α : Type} {n : Nat} (p : BitProgram α n)
    (source : Nat → UInt64) (start : Nat) :
    interpret (optionTapeBit source) p (tapeState source start).1 (tapeState source start).2=
      some ((run p (tapeBits source start n),
        (tapeState source (start+(run p (tapeBits source start n)).2)).1),
        (tapeState source (start+(run p (tapeBits source start n)).2)).2) := by
  rw [interpret_optionTape_lift,interpret_tape]

end Stochastic.BitProgram
