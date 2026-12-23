-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Std
@[expose] public section

namespace Stochastic.ChaCha20

/-- RFC 8439 uses eight little-endian 32-bit key words and three nonce words. -/
abbrev Key := Vector UInt32 8
abbrev Nonce := Vector UInt32 3
abbrev State := Vector UInt32 16

/-- The rotation is on 32-bit words; UInt32 addition reduces modulo 2^32. -/
def rotate (x : UInt32) (n : UInt32) : UInt32 :=
  (x <<< n) ||| (x >>> (32 - n))

/-- RFC 8439 §2.1, in precisely the stated order. -/
def quarter (a b c d : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let a := a + b
  let d := rotate (d ^^^ a) 16
  let c := c + d
  let b := rotate (b ^^^ c) 12
  let a := a + b
  let d := rotate (d ^^^ a) 8
  let c := c + d
  let b := rotate (b ^^^ c) 7
  (a, b, c, d)

/-- Apply a quarter round to the four indicated positions. The indices are
bounded by their types, including during native execution. -/
def quarterAt (s : State) (a b c d : Fin 16) : State :=
  let q := quarter s[a] s[b] s[c] s[d]
  (((s.set a q.1).set b q.2.1).set c q.2.2.1).set d q.2.2.2

/-- RFC 8439 §2.3: four column rounds followed by four diagonal rounds. -/
def doubleRound (s : State) : State :=
  let s := quarterAt s 0 4 8 12
  let s := quarterAt s 1 5 9 13
  let s := quarterAt s 2 6 10 14
  let s := quarterAt s 3 7 11 15
  let s := quarterAt s 0 5 10 15
  let s := quarterAt s 1 6 11 12
  let s := quarterAt s 2 7 8 13
  quarterAt s 3 4 9 14

def rounds : Nat → State → State
  | 0, s => s
  | n + 1, s => rounds n (doubleRound s)

def initial (key : Key) (nonce : Nonce) (counter : UInt32) : State :=
  #v[0x61707865, 0x3320646e, 0x79622d32, 0x6b206574,
     key[0], key[1], key[2], key[3], key[4], key[5], key[6], key[7],
     counter, nonce[0], nonce[1], nonce[2]]

/-- The 64-byte block before little-endian serialization. This is the RFC
8439 block function, with ten double rounds and feed-forward addition. -/
def block (key : Key) (nonce : Nonce) (counter : UInt32) : State :=
  let s := initial key nonce counter
  (rounds 10 s).zipWith (· + ·) s

/-- Read each adjacent pair of RFC words as one little-endian UInt64. -/
def word (s : State) (i : Fin 8) : UInt64 :=
  s[2 * i.val].toUInt64 ||| (s[2 * i.val + 1].toUInt64 <<< 32)

/-- Fixed-length expansion. `Fin 2^32` prevents counter reuse by wraparound;
the caller must establish that its final block index fits this type. -/
def expand (key : Key) (nonce : Nonce) (n : Nat)
    (fits : (n + 7) / 8 ≤ 2^32) : Vector UInt64 n :=
  Vector.ofFn fun i =>
    let counter : Fin (2^32) := ⟨i.val / 8, by omega⟩
    word (block key nonce (UInt32.ofNat counter.val)) ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩

theorem rounds_zero (s : State) : rounds 0 s = s := rfl

theorem rounds_succ (n : Nat) (s : State) :
    rounds (n + 1) s = rounds n (doubleRound s) := rfl

/-- RFC 8439 §2.1.1. This equality is checked by Lean's logical evaluator. -/
theorem rfc_quarter_vector :
    quarter 0x11111111 0x01020304 0x9b8d6f43 0x01234567 =
      (0xea2a92f4, 0xcb1cf8ce, 0x4581472e, 0x5881c4bb) := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
/-- RFC 8439 §2.3.2, including the feed-forward addition. -/
theorem rfc_block_vector :
    block #v[0x03020100, 0x07060504, 0x0b0a0908, 0x0f0e0d0c,
             0x13121110, 0x17161514, 0x1b1a1918, 0x1f1e1d1c]
      #v[0x09000000, 0x4a000000, 0] 1 =
      #v[0xe4e7f110, 0x15593bd1, 0x1fdd0f50, 0xc47120a3,
         0xc7f4d1c7, 0x0368c033, 0x9aaa2204, 0x4e6cd4c3,
         0x466482d2, 0x09aa9f07, 0x05d7c214, 0xa2028bd9,
         0xd19c12b5, 0xb94e16de, 0xe883d0cb, 0x4e3c50a2] := by
  apply Vector.ext
  intro i hi
  simp only [block, Vector.getElem_zipWith]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +revert

end Stochastic.ChaCha20
