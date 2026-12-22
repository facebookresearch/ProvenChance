-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Analysis.Walsh.Timeline
public import Stochastic.Randomness.Walsh.Law
public import Stochastic.Runtime
@[expose] public section

namespace StochasticTests.WalshThree
open Stochastic

def ensure (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

def bits (k raw : Nat) : WalshBlock.Bits k := fun i => raw / 2^i.val % 2 == 1

def mask {k : Nat} (data : WalshBlock.Bits k) : Nat :=
  (List.finRange k).foldl (fun result i => result + if data i then 2^i.val else 0) 0

/-- Integer arithmetic reference: no Walsh character, function encoding,
finite product, or UInt64 mixing operation is used. -/
def referenceCharacter (k address seed : Nat) : ℤ := Id.run do
  let mut parity := false
  for i in [:k] do
    if address / 2^i % 2 == 1 && seed / 2^i % 2 == 1 then parity := !parity
  return if parity then -1 else 1

def referenceSign (bit : Bool) : ℤ := if bit then -1 else 1

def referenceMix (state : Nat) : Nat :=
  let z := (Nat.xor state (state / 2^30) * 0xbf58476d1ce4e5b9) % 2^64
  let z := (Nat.xor z (z / 2^27) * 0x94d049bb133111eb) % 2^64
  Nat.xor z (z / 2^31)

def referenceBits (count initial : Nat) : Nat × Nat := Id.run do
  let mut state := initial % 2^64
  let mut result := 0
  for i in [:count] do
    state := (state + 0x9e3779b97f4a7c15) % 2^64
    if referenceMix state % 2 == 0 then result := result + 2^i
  return (result, state)

/-- A bounded reference search uses only scalar integer arithmetic.
Failure is explicit rather than a fabricated index. -/
def referenceDecode (n : Nat) : Option (Nat × Nat × Nat) := Id.run do
  let mut remaining := n
  for k in [:n+1] do
    let width := 2^k
    let length := width / (k+1) * width
    if remaining < length then return some (k, remaining / width, remaining % width)
    remaining := remaining - length
  return none

def source (initial : Nat) : WalshTimeline.Source := fun k =>
  (bits k ((initial+1)*(k+7)), bits (WalshSchedule.multiplicity k) ((initial+3)*(k+11)))

def referenceTimed (initial k block address : Nat) : ℤ :=
  referenceSign (((initial+3)*(k+11) / 2^block % 2) == 1) *
    referenceCharacter k address (Nat.xor (((initial+1)*(k+7)) % 2^k) block)

def run : IO Unit := do
  let mut characters := 0
  let mut levels := 0
  let mut samplers := 0
  let mut pairs := 0
  let mut triples := 0
  let profiles := [0, 1, 17, 2^64-1, 0x123456789abcdef]
  for k in [:7] do
    let width := 2^k
    for seed in [:width] do
      for common in [false, true] do
        let actualSeed : WalshBlock.Seed k := (common, bits k seed)
        let mut total : ℤ := 0
        for address in [:width] do
          let actual := WalshBlock.value (bits k address) actualSeed
          let expected := referenceSign common * referenceCharacter k address seed
          ensure (actual == expected && (actual == 1 || actual == -1))
            s!"Walsh character differs from integer reference at {k}/{address}/{seed}"
          total := total + actual
          characters := characters + 1
        let expected := referenceSign common * if seed == 0 then (width : ℤ) else 0
        ensure (total == expected) s!"Walsh block sum differs at {k}/{seed}"
    for initial in profiles do
      let expected := referenceBits (k+1) initial
      match (WalshBlock.seedProgram k).run ⟨UInt64.ofNat initial⟩ with
      | .error error => throw (IO.userError s!"Walsh sampler unexpectedly failed: {repr error}")
      | .ok (seed, final) =>
        ensure (seed.1 == (expected.1 % 2 == 1) && mask seed.2 == expected.1 / 2 &&
          final.state.toNat == expected.2) s!"Executed Walsh seed differs at {k}/{initial}"
        samplers := samplers + 1
    if k < 4 then
      for a in [:width] do
        for b in [a+1:width] do
          let mut counts : Array Nat := Array.replicate 4 0
          for seed in [:width] do
            for common in [false, true] do
              let data : WalshBlock.Seed k := (common, bits k seed)
              let first := WalshBlock.value (bits k a) data == -1
              let second := WalshBlock.value (bits k b) data == -1
              let index := (if first then 1 else 0) + (if second then 2 else 0)
              counts := counts.modify index (fun count => count+1)
          ensure (counts.size == 4 && counts.all (fun count => count == 2*width/4))
            s!"Exact pairwise bit law differs at {k}/{a}/{b}"
          pairs := pairs + 1
          for c in [b+1:width] do
            let mut tripleCounts : Array Nat := Array.replicate 8 0
            for seed in [:width] do
              for common in [false, true] do
                let data : WalshBlock.Seed k := (common, bits k seed)
                let first := WalshBlock.value (bits k a) data == -1
                let second := WalshBlock.value (bits k b) data == -1
                let third := WalshBlock.value (bits k c) data == -1
                let index := (if first then 1 else 0) + (if second then 2 else 0) +
                  (if third then 4 else 0)
                tripleCounts := tripleCounts.modify index (fun count => count+1)
            ensure (tripleCounts.size == 8 && tripleCounts.all (fun count => count == 2*width/8))
              s!"Exact three-wise bit law differs at {k}/{a}/{b}/{c}"
            triples := triples + 1
  for k in [:5] do
    let width := 2^k
    let m := WalshSchedule.multiplicity k
    ensure (m == width/(k+1)) s!"Level multiplicity differs at {k}"
    for r in List.finRange m do
      ensure (mask (WalshTimeline.offset k r) == r.val) s!"Walsh offset encoding differs at {k}"
    let mut spikes := 0
    for seed in [:width] do
      for signs in [:2^m] do
        let data : WalshTimeline.LevelSeed k := (bits k seed, bits m signs)
        let mut total : ℤ := 0
        for r in List.finRange m do
          for address in [:width] do
            let actual := WalshLevel.value (WalshTimeline.offset k) (r, bits k address) data
            let expected := referenceSign (signs / 2^r.val % 2 == 1) *
              referenceCharacter k address (Nat.xor seed r.val)
            ensure (actual == expected) s!"Shifted level differs at {k}/{seed}/{signs}"
            total := total + actual
            levels := levels + 1
        ensure (total.natAbs == if seed < m then width else 0) s!"Level spike differs at {k}"
        if total != 0 then spikes := spikes+1
    ensure (spikes == m*2^m) s!"Exact finite spike probability differs at {k}"
    for initial in profiles do
      let expected := referenceBits (k+m) initial
      match (WalshTimeline.levelProgram k).run ⟨UInt64.ofNat initial⟩ with
      | .error error => throw (IO.userError s!"Level sampler unexpectedly failed: {repr error}")
      | .ok (seed, final) =>
        ensure (mask seed.1 == expected.1 % width && mask seed.2 == expected.1 / width &&
          final.state.toNat == expected.2) s!"Executed level seed differs at {k}/{initial}"
        samplers := samplers + 1
  let mut timelineCount := 0
  let mut times := 0
  let mut prefixes := 0
  for n in [:513] do
    let expected ← match referenceDecode n with
      | some location => pure location
      | none => throw (IO.userError s!"Independent timeline search did not cover {n}")
    let actual := WalshTimeline.timeline.symm n
    ensure (actual.1 == expected.1 && actual.2.1.val == expected.2.1 &&
      mask actual.2.2 == expected.2.2 && WalshTimeline.timeline actual == n)
      s!"All-time timeline encoding differs at {n}"
    timelineCount := timelineCount+1
  for initial in [0, 1, 17, 255] do
    let mut total : ℤ := 0
    for n in [:513] do
      let location ← match referenceDecode n with
        | some location => pure location
        | none => throw (IO.userError s!"Independent time reference did not cover {n}")
      if [0, 1, 2, 3, 7, 31, 127, 255, 512].contains n then
        ensure (WalshTimeline.prefixSum n (source initial) == total)
          s!"All-time partial sum differs at {initial}/{n}"
        prefixes := prefixes+1
      let expected := referenceTimed initial location.1 location.2.1 location.2.2
      ensure (WalshTimeline.timedValue n (source initial) == expected)
        s!"All-time output differs at {initial}/{n}"
      total := total+expected
      times := times+1
  ensure (characters == 10922 && levels == 6698 && samplers == 60 && pairs == 35 &&
    triples == 60 && timelineCount == 513 && times == 2052 && prefixes == 36)
    "Walsh independent-reference fixture coverage differs"
  IO.println s!"walsh-three: {characters} character, {levels} level, {samplers} sampler and {timelineCount} timeline references"
  IO.println s!"walsh-three laws: {pairs} pair, {triples} triple, {times} timed and {prefixes} prefix references"

end StochasticTests.WalshThree
