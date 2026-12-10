-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.CharP.Two

@[expose] public section

/-! An algebraic irreducibility certificate for the binary degree-32 field.
All supplied squaring and Bezout equations are checked using characteristic-two
identities and additive normalization. No external polynomial computation is
trusted. The proof avoids expanding the cross terms of polynomial squares. -/

namespace Stochastic.BinaryField

open Polynomial

private theorem numeral_2 : (2 : Polynomial (ZMod 2)) = 0 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 2

private theorem numeral_3 : (3 : Polynomial (ZMod 2)) = 1 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 3

private theorem numeral_4 : (4 : Polynomial (ZMod 2)) = 0 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 4

private theorem numeral_5 : (5 : Polynomial (ZMod 2)) = 1 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 5

private theorem numeral_6 : (6 : Polynomial (ZMod 2)) = 0 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 6

private theorem numeral_7 : (7 : Polynomial (ZMod 2)) = 1 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 7

private theorem numeral_8 : (8 : Polynomial (ZMod 2)) = 0 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 8

private theorem numeral_9 : (9 : Polynomial (ZMod 2)) = 1 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 9

private theorem numeral_10 : (10 : Polynomial (ZMod 2)) = 0 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 10

private theorem numeral_11 : (11 : Polynomial (ZMod 2)) = 1 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 11

private theorem numeral_12 : (12 : Polynomial (ZMod 2)) = 0 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 12

private theorem numeral_13 : (13 : Polynomial (ZMod 2)) = 1 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 13

private theorem numeral_14 : (14 : Polynomial (ZMod 2)) = 0 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 14

private theorem numeral_15 : (15 : Polynomial (ZMod 2)) = 1 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 15

private theorem numeral_16 : (16 : Polynomial (ZMod 2)) = 0 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 16

private theorem numeral_17 : (17 : Polynomial (ZMod 2)) = 1 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 17

private theorem numeral_18 : (18 : Polynomial (ZMod 2)) = 0 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 18

private theorem numeral_19 : (19 : Polynomial (ZMod 2)) = 1 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 19

private theorem numeral_20 : (20 : Polynomial (ZMod 2)) = 0 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 20

private theorem numeral_21 : (21 : Polynomial (ZMod 2)) = 1 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 21

private theorem numeral_22 : (22 : Polynomial (ZMod 2)) = 0 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 22

private theorem numeral_23 : (23 : Polynomial (ZMod 2)) = 1 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 23

private theorem numeral_24 : (24 : Polynomial (ZMod 2)) = 0 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 24

private theorem numeral_25 : (25 : Polynomial (ZMod 2)) = 1 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 25

private theorem numeral_26 : (26 : Polynomial (ZMod 2)) = 0 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 26

private theorem numeral_27 : (27 : Polynomial (ZMod 2)) = 1 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 27

private theorem numeral_28 : (28 : Polynomial (ZMod 2)) = 0 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 28

private theorem numeral_29 : (29 : Polynomial (ZMod 2)) = 1 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 29

private theorem numeral_30 : (30 : Polynomial (ZMod 2)) = 0 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 30

private theorem numeral_31 : (31 : Polynomial (ZMod 2)) = 1 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 31

private theorem numeral_32 : (32 : Polynomial (ZMod 2)) = 0 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 32

private theorem numeral_33 : (33 : Polynomial (ZMod 2)) = 1 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 33

private theorem numeral_34 : (34 : Polynomial (ZMod 2)) = 0 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 34

private theorem numeral_35 : (35 : Polynomial (ZMod 2)) = 1 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 35

private theorem numeral_36 : (36 : Polynomial (ZMod 2)) = 0 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 36

private theorem numeral_37 : (37 : Polynomial (ZMod 2)) = 1 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 37

private theorem numeral_38 : (38 : Polynomial (ZMod 2)) = 0 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 38

private theorem numeral_39 : (39 : Polynomial (ZMod 2)) = 1 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 39

private theorem numeral_40 : (40 : Polynomial (ZMod 2)) = 0 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 40

private theorem numeral_41 : (41 : Polynomial (ZMod 2)) = 1 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 41

private theorem numeral_42 : (42 : Polynomial (ZMod 2)) = 0 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 42

private theorem numeral_43 : (43 : Polynomial (ZMod 2)) = 1 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 43

private theorem numeral_44 : (44 : Polynomial (ZMod 2)) = 0 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 44

private theorem numeral_45 : (45 : Polynomial (ZMod 2)) = 1 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 45

private theorem numeral_46 : (46 : Polynomial (ZMod 2)) = 0 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 46

private theorem numeral_47 : (47 : Polynomial (ZMod 2)) = 1 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 47

private theorem numeral_48 : (48 : Polynomial (ZMod 2)) = 0 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 48

private theorem numeral_49 : (49 : Polynomial (ZMod 2)) = 1 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 49

private theorem numeral_50 : (50 : Polynomial (ZMod 2)) = 0 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 50

private theorem numeral_51 : (51 : Polynomial (ZMod 2)) = 1 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 51

private theorem numeral_52 : (52 : Polynomial (ZMod 2)) = 0 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 52

private theorem numeral_53 : (53 : Polynomial (ZMod 2)) = 1 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 53

private theorem numeral_54 : (54 : Polynomial (ZMod 2)) = 0 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 54

private theorem numeral_55 : (55 : Polynomial (ZMod 2)) = 1 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 55

private theorem numeral_56 : (56 : Polynomial (ZMod 2)) = 0 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 56

private theorem numeral_57 : (57 : Polynomial (ZMod 2)) = 1 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 57

private theorem numeral_58 : (58 : Polynomial (ZMod 2)) = 0 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 58

private theorem numeral_59 : (59 : Polynomial (ZMod 2)) = 1 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 59

private theorem numeral_60 : (60 : Polynomial (ZMod 2)) = 0 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 60

private theorem numeral_61 : (61 : Polynomial (ZMod 2)) = 1 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 61

private theorem numeral_62 : (62 : Polynomial (ZMod 2)) = 0 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 62

private theorem numeral_63 : (63 : Polynomial (ZMod 2)) = 1 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 63

private theorem numeral_64 : (64 : Polynomial (ZMod 2)) = 0 :=
  by simpa using CharP.natCast_eq_natCast_mod (Polynomial (ZMod 2)) 2 64

private theorem neg_eq_self (a : Polynomial (ZMod 2)) : -a = a := by
  apply neg_eq_iff_add_eq_zero.mpr
  rw [← two_mul, numeral_2, zero_mul]

attribute [local simp] numeral_2 numeral_3 numeral_4 numeral_5 numeral_6 numeral_7 numeral_8 numeral_9 numeral_10 numeral_11 numeral_12 numeral_13 numeral_14 numeral_15 numeral_16 numeral_17 numeral_18 numeral_19 numeral_20 numeral_21 numeral_22 numeral_23 numeral_24 numeral_25 numeral_26 numeral_27 numeral_28 numeral_29 numeral_30 numeral_31 numeral_32 numeral_33 numeral_34 numeral_35 numeral_36 numeral_37 numeral_38 numeral_39 numeral_40 numeral_41 numeral_42 numeral_43 numeral_44 numeral_45 numeral_46 numeral_47 numeral_48 numeral_49 numeral_50 numeral_51 numeral_52 numeral_53 numeral_54 numeral_55 numeral_56 numeral_57 numeral_58 numeral_59 numeral_60 numeral_61 numeral_62 numeral_63 numeral_64 neg_eq_self

noncomputable def modulus : Polynomial (ZMod 2) := X^32+X^22+X^2+X+1

set_option maxHeartbeats 4000000 in
noncomputable def remainder : Nat → Polynomial (ZMod 2)
  | 0 => X
  | 1 => X^2
  | 2 => X^4
  | 3 => X^8
  | 4 => X^16
  | 5 => X^22+X^2+X+1
  | 6 => X^24+X^14+X^13+X^12+X^3+1
  | 7 => X^26+X^24+X^18+X^17+X^16+X^8+X^7+1
  | 8 => X^28+X^26+X^24+X^22+X^21+X^20+X^18+X^17+X^14+X^12+X^11+X^10+X^8+X^7+X^5+X^3+X^2+1
  | 9 => X^30+X^26+X^25+X^21+X^18+X^17+X^16+X^15+X^14+X^13+X^12+X^9+X^7+X^4+1
  | 10 => X^29+X^21+X^20+X^18+X^14+X^8+X^6+X^5+X^3+X
  | 11 => X^30+X^28+X^27+X^22+X^18+X^17+X^11+X^10+X^9+X^7+X^6+X^5+X^4+X+1
  | 12 => X^29+X^28+X^26+X^25+X^24+X^23+X^19+X^16+X^15+X^12+X^9+X^4+X^3+1
  | 13 => X^27+X^25+X^22+X^21+X^19+X^12+X^11+X^9+X^8+X^7+1
  | 14 => X^30+X^28+X^23+X^22+X^20+X^19+X^16+X^14+X^12+X^11+X^9+X^7+X^6+X^2+X
  | 15 => X^30+X^29+X^28+X^26+X^25+X^24+X^20+X^19+X^13+X^8+X^7+X^6+X^3+X^2+X+1
  | 16 => X^29+X^28+X^27+X^25+X^24+X^21+X^20+X^15+X^11+X^9+X^7+X^6+X^5+X
  | 17 => X^30+X^28+X^27+X^26+X^25+X^24+X^23+X^22+X^20+X^19+X^16+X^15+X^14+X^13+X^12+X^11+X^6+X^5+X^3+X^2+X+1
  | 18 => X^30+X^29+X^25+X^24+X^23+X^22+X^21+X^20+X^18+X^17+X^16+X^11+X^10+X^9+X^8+X^6+X^4+X^2+1
  | 19 => X^29+X^27+X^26+X^22+X^20+X^18+X^15+X^13+X^12+X^11+X^9+X^4+1
  | 20 => X^27+X^26+X^23+X^21+X^20+X^17+X^16+X^12+X^11+X^9+X^8+X^7+X^5+X^4+X^2+X
  | 21 => X^30+X^26+X^23+X^21+X^20+X^18+X^15+X^14+X^13+X^12+X^9+X^6+X^5+X+1
  | 22 => X^29+X^26+X^24+X^22+X^21+X^19+X^16+X^15+X^14+X^12+X^10+X^2+1
  | 23 => X^30+X^28+X^27+X^26+X^21+X^14+X^13+X^12+X^8+X^7+X^6+X^3+X
  | 24 => X^29+X^26+X^25+X^23+X^21+X^19+X^18+X^15+X^14+X^13+X^10+X^9+X^8+X^5+X^3
  | 25 => X^27+X^22+X^21+X^20+X^19+X^18+X^17+X^16+X^15+X^14+X^9+X^8+X^6
  | 26 => X^26+X^23+X^22+X^18+X^16+X^11+X^9+X^7+X^5+X^3+X^2
  | 27 => X^24+X^21+X^20+X^18+X^16+X^15+X^14+X^13+X^11+X^6+X^3+X^2
  | 28 => X^22+X^18+X^17+X^16+X^11+X^9+X^7+X^6+X^5
  | 29 => X^26+X^18+X^13+X^10+X^6+X^5+X^4+X^2+X+1
  | 30 => X^21+X^11+X^8+X^6+X^5+X
  | 31 => X^16+X^11+X+1
  | 32 => X
  | _ => 0

set_option maxHeartbeats 4000000 in
noncomputable def quotient : Nat → Polynomial (ZMod 2)
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 1
  | 5 => X^12+X^2
  | 6 => X^16+X^6
  | 7 => X^20+X^16+X^10+X^6+X^4+X^2
  | 8 => X^24+X^20+X^16+X^14+X^12+X^8+X^6
  | 9 => X^28+X^20+X^4+X^2+1
  | 10 => X^26+X^16+X^10+X^8+X^6+X^4+1
  | 11 => X^28+X^24+X^22+X^18+X^14+X^8+X^2
  | 12 => X^26+X^24+X^20+X^18+X^10+X^8+X^6
  | 13 => X^22+X^18+X^10+X^8+X^6+1
  | 14 => X^28+X^24+X^18+X^12+X^6+X^2+1
  | 15 => X^28+X^26+X^24+X^20+X^14+X^10+X^8+X^6+X^4+1
  | 16 => X^26+X^24+X^22+X^18+X^14+X^12+X^10+X^4+X^2+1
  | 17 => X^28+X^24+X^22+X^20+X^16+X^10+X^8
  | 18 => X^28+X^26+X^14+X^12+X^10+X^8
  | 19 => X^26+X^22+X^20+X^16+X^10+X^8+X^6+X^4+1
  | 20 => X^22+X^20+X^14+X^12+X^8+X^4+1
  | 21 => X^28+X^20+X^18+X^14
  | 22 => X^26+X^20+X^12+X^6+X^2+1
  | 23 => X^28+X^24+X^22+X^20+X^18+X^14+X^12+X^8+X^4+X^2
  | 24 => X^26+X^20+X^18+X^16+X^14+X^8
  | 25 => X^22+X^10+X^8+X^6+X^4+X^2
  | 26 => X^20+X^14+X^12+X^10+X^2
  | 27 => X^16+X^10+X^8+X^6+X^4
  | 28 => X^12+X^4+1
  | 29 => X^20+X^10+X^4+1
  | 30 => X^10+1
  | 31 => 1
  | _ => 0

open scoped CharTwo in
set_option maxHeartbeats 8000000 in
theorem squaring_certificate (i : Fin 32) :
    (remainder i.val)^2 = modulus * quotient i.val + remainder (i.val+1) := by
  fin_cases i <;> simp only [remainder, quotient, modulus] <;>
    simp only [mul_add, add_mul, CharTwo.add_sq, ← pow_mul, ← pow_add, ← pow_succ',
      mul_one, one_mul, one_pow] <;>
    norm_num1 <;> abel_nf <;> simp [zsmul_eq_mul]

noncomputable def bezoutLeft : Polynomial (ZMod 2) := X^24+X^18+X^16+X^12+X^9+X^6+X^5+X^4+X^3+X+1
noncomputable def bezoutRight : Polynomial (ZMod 2) := X^27+X^26+X^24+X^22+X^21+X^20+X^19+X^18+X^14+X^13+X^7+X^4+X^2+1

open scoped CharTwo in
set_option maxHeartbeats 8000000 in
theorem bezout_certificate : bezoutLeft * modulus + bezoutRight * (remainder 16-X) = 1 := by
  simp only [bezoutLeft, bezoutRight, modulus, remainder, sub_eq_add_neg, CharTwo.neg_eq]
  simp only [mul_add, add_mul, ← pow_add, ← pow_succ', ← pow_succ, ← pow_two, ← pow_mul,
    mul_one, one_mul]
  norm_num1
  abel_nf
  simp [zsmul_eq_mul]

theorem modulus_degree : modulus.natDegree = 32 := by
  unfold modulus
  compute_degree <;> norm_num

theorem modulus_monic : modulus.Monic := by
  unfold modulus
  convert monic_X_pow_add (p := (X^22+X^2+X+1 : Polynomial (ZMod 2))) (n := 32)
    (by compute_degree; norm_num) using 1
  ring

end Stochastic.BinaryField
