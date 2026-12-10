-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.BitOptionTape

@[expose] public section
namespace Stochastic.BitProgram

def partialWordTape (reader : Nat → Option UInt64) : StateT Nat Option UInt64 :=
  fun index => (reader index).bind (fun word => some (word,index+1))

def partialTapeBit (reader : Nat → Option UInt64) : StateT Buffer (StateT Nat Option) Bool :=
  bufferedBit (partialWordTape reader)

/-- The recorded source has an actual exhausted outcome. -/
def finiteReader (words : Array UInt64) (index : Nat) : Option UInt64 :=
  if h : index < words.size then some words[index] else none

def finiteTapeBit (words : Array UInt64) : StateT Buffer (StateT Nat Option) Bool :=
  partialTapeBit (finiteReader words)

theorem partialTapeBit_agree (reader : Nat → Option UInt64) (source : Nat → UInt64)
    (buffer : Buffer) (position : Nat)
    (hread : pop buffer=none → reader position=some (source position)) :
    partialTapeBit reader buffer position=optionTapeBit source buffer position := by
  unfold partialTapeBit optionTapeBit bufferedBit
  cases hp : pop buffer with
  | none =>
      have hr := hread hp
      change (partialWordTape reader position).bind
        (fun (word,next) => some (freshBit word buffer,next)) = _
      unfold partialWordTape
      rw [hr]
      rfl
  | some result => rfl

theorem tapeState_empty_reader_lt (source : Nat → UInt64) (used W : Nat)
    (hu : used < W*64) (he : pop (tapeState source used).1=none) :
    (tapeState source used).2 < W := by
  by_cases hz : used=0
  · subst used
    change 0 < W
    omega
  · by_cases havail : (used-1)%64+1 < 64
    · have ho : (tapeState source used).1.offset.val < 64 := by
        simpa only [tapeState,hz,↓reduceIte] using havail
      rw [pop_available _ ho] at he
      cases he
    · simp only [tapeState,hz,↓reduceIte]
      have hr := Nat.mod_lt (used-1) (by decide : 0 < 64)
      omega

theorem partialTapeBit_step (reader : Nat → Option UInt64) (source : Nat → UInt64)
    (W used : Nat) (hagrees : ∀ j < W, reader j=some (source j)) (hu : used < W*64) :
    partialTapeBit reader (tapeState source used).1 (tapeState source used).2=
      some ((tapeBitAt source used,(tapeState source (used+1)).1),(tapeState source (used+1)).2) := by
  have hr : pop (tapeState source used).1=none →
      reader (tapeState source used).2=some (source (tapeState source used).2) := by
    intro he
    exact hagrees _ (tapeState_empty_reader_lt source used W hu he)
  rw [partialTapeBit_agree reader source _ _ hr,optionTapeBit_lift,tapeBit_step]

/-- A finite reader agrees with the complete buffered model whenever the
actual consumed prefix is available. The written budget need not fit. -/
theorem interpret_partialTape {α : Type} {n : Nat} (p : BitProgram α n)
    (reader : Nat → Option UInt64) (source : Nat → UInt64) (W start : Nat)
    (hagrees : ∀ j < W, reader j=some (source j))
    (hcost : start+(run p (tapeBits source start n)).2 ≤ W*64) :
    interpret (partialTapeBit reader) p (tapeState source start).1 (tapeState source start).2=
      some ((run p (tapeBits source start n),
        (tapeState source (start+(run p (tapeBits source start n)).2)).1),
        (tapeState source (start+(run p (tapeBits source start n)).2)).2) := by
  induction p generalizing start with
  | pure value => rfl
  | @draw n next ih =>
    have hc : start+1+(run (next (tapeBitAt source start)) (tapeBits source (start+1) n)).2 ≤ W*64 := by
      rw [tapeBits_cons,run_cons] at hcost
      simpa only [increment,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hcost
    have hu : start < W*64 := by omega
    change (partialTapeBit reader (tapeState source start).1 (tapeState source start).2).bind
      (fun ((bit,nextBuffer),nextPosition) =>
        (interpret (partialTapeBit reader) (next bit) nextBuffer nextPosition).bind
          (fun ((result,finalBuffer),finalPosition) => some ((increment result,finalBuffer),finalPosition))) = _
    rw [partialTapeBit_step reader source W start hagrees hu,Option.bind_some]
    dsimp only
    rw [ih (tapeBitAt source start) (start+1) hc]
    simp only [Option.bind_some,tapeBits_cons,run_cons,increment,Nat.add_assoc,Nat.add_comm]

theorem finiteReader_agree (words : Array UInt64) (source : Nat → UInt64)
    (hagrees : ∀ i : Fin words.size, source i.val=words[i.val]) :
    ∀ j < words.size, finiteReader words j=some (source j) := by
  intro j hj
  simp only [finiteReader,dite_eq_left hj]
  rw [hagrees ⟨j,hj⟩]

theorem finiteTapeBit_exhausted (words : Array UInt64) (buffer : Buffer) (position : Nat)
    (he : pop buffer=none) (hp : words.size ≤ position) :
    finiteTapeBit words buffer position=none := by
  unfold finiteTapeBit partialTapeBit bufferedBit
  rw [he]
  change (partialWordTape (finiteReader words) position).bind _ = none
  unfold partialWordTape
  simp only [finiteReader,dite_eq_right (by omega : ¬position < words.size),Option.bind_none]

end Stochastic.BitProgram
