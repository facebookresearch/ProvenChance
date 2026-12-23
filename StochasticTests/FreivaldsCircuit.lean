-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Algorithms.Freivalds.PRF
@[expose] public section

namespace StochasticTests.FreivaldsCircuit
open Stochastic

def ensure (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

def referenceMix (seed : Nat) : Nat :=
  let z := (seed + 0x9e3779b97f4a7c15) % 2^64
  let z := (Nat.xor z (z / 2^30) * 0xbf58476d1ce4e5b9) % 2^64
  let z := (Nat.xor z (z / 2^27) * 0x94d049bb133111eb) % 2^64
  Nat.xor z (z / 2^31)

/-- Integer inverse constants generate exact admission-boundary fixtures.
Every generated input is checked by the independent forward integer mix. -/
def referenceSeed (output : Nat) : UInt64 :=
  let z := Nat.xor (Nat.xor output (output / 2^31)) (output / 2^62)
  let z := z * 0x319642b2d24d8ec3 % 2^64
  let z := Nat.xor (Nat.xor z (z / 2^27)) (z / 2^54)
  let z := z * 0x96de1b173f119089 % 2^64
  let z := Nat.xor (Nat.xor z (z / 2^30)) (z / 2^60)
  UInt64.ofNat ((z + 2^64 - 0x9e3779b97f4a7c15) % 2^64)

def desiredMixed (profile i : Nat) : Nat :=
  match profile with
  | 0 => 0
  | 1 => (i+1)*2^32+17
  | 2 => (4294967291-1)*2^32+(4294967291-1)
  | 3 => 4294967291*2^32+1
  | 4 => 2^32+4294967291
  | 5 => 2^64-1
  | _ => (i*i+7)*2^32+(19*i+11)

def aEntry (i j : Nat) : Nat := (i+3)*(j+5) + if i=j then 1 else 0
def bEntry (i j : Nat) : Nat := 7*i+11*j+1
def cEntry (N : Nat) (wrong : Bool) (i j : Nat) : Nat :=
  let product := ((List.range N).map (fun k => aEntry i k * bEntry k j)).sum
  (product + if wrong && i==0 && j==0 then 1 else 0) % 4294967291

/-- Plain integer modular dot products, independent of ZMod, seededCheck,
the word instruction set and the native matrix/vector implementation. -/
def referenceOutcome (N : Nat) (wrong : Bool) (source : Fin N → UInt64) : Option Bool :=
  let mixed := (List.finRange N).map (fun i => referenceMix (source i).toNat)
  if !(mixed.all (fun z => z/2^32 < 4294967291 && z%2^32 < 4294967291)) then none
  else
    let vector := (mixed.map (· / 2^32)).toArray
    let bv := ((List.range N).map (fun i =>
      ((List.range N).map (fun j => bEntry i j * (vector[j]?).getD 0)).sum % 4294967291)).toArray
    some ((List.range N).all (fun i =>
      ((List.range N).map (fun j => aEntry i j * (bv[j]?).getD 0)).sum % 4294967291 ==
      ((List.range N).map (fun j => cEntry N wrong i j * (vector[j]?).getD 0)).sum % 4294967291))

def checkDimension (N : Nat) (small : N ≤ 8) : IO Nat := do
  let A : Freivalds.MatrixN Seed64.prime N := fun i j => (aEntry i.val j.val : Nat)
  let B : Freivalds.MatrixN Seed64.prime N := fun i j => (bEntry i.val j.val : Nat)
  have horizon : N ≤ WordOracle.domain := by
    change N ≤ 34359738368
    omega
  let mut fixtures := 0
  for wrong in [false, true] do
    let C : Freivalds.MatrixN Seed64.prime N := fun i j => (cEntry N wrong i.val j.val : Nat)
    let code := Freivalds.Circuit.compile A B C
    let oracleCode := WordOracle.compile horizon code
    ensure (code.cost == 60*N^3+343*N^2+460*N+52)
      s!"Freivalds word cost mismatch at dimension {N}"
    ensure (WordOracle.cost oracleCode == 60*N^3+343*N^2+466*N+52 &&
      WordOracle.queries code == N && WordOracle.queries oracleCode == N)
      s!"Freivalds oracle cost/query mismatch at dimension {N}"
    for profile in List.range 7 do
      let source : Fin N → UInt64 := fun i => referenceSeed (desiredMixed profile i.val)
      for i in List.finRange N do
        ensure (referenceMix (source i).toNat == desiredMixed profile i.val)
          "Integer inverse fixture failed its independent forward check"
      let expected := referenceOutcome N wrong source
      ensure (Freivalds.seededCheck A B C source == expected)
        s!"Seeded field checker differs from integer reference at {N}/{profile}/{wrong}"
      ensure (code.run source == (expected == some true))
        s!"Compiled checker differs from integer reference at {N}/{profile}/{wrong}"
      let words := Array.ofFn source
      let oracle : WordOracle.Oracle := fun address => (words[address.val]?).getD 0
      ensure (oracleCode.run oracle == (expected == some true))
        s!"Compiled oracle differs from integer reference at {N}/{profile}/{wrong}"
      fixtures := fixtures + 1
  return fixtures

def run : IO Unit := do
  let mut count := 0
  for N in [0, 1, 2, 3, 5, 8] do
    if small : N ≤ 8 then count := count + (← checkDimension N small)
    else throw (IO.userError "Invalid native matrix fixture dimension")
  ensure (count == 84) "Native matrix fixture coverage differs"
  IO.println s!"freivalds-circuit: {count} integer-reference fixtures, exact costs and queries"

end StochasticTests.FreivaldsCircuit
