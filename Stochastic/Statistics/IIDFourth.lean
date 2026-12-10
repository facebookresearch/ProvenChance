-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Expectation

@[expose] public section

/-! Centered IID finite-program moments. The fourth formula does not assume
symmetry or a vanishing third moment: the two odd cross terms cancel because
the new and accumulated first moments are zero. -/

namespace Stochastic.IIDFourth

open scoped BigOperators

variable {α : Type*}

noncomputable def total {n : Nat} (f : α → ℝ) (values : Fin n → α) : ℝ :=
  ∑ i : Fin n, f (values i)

theorem total_cons {n : Nat} (f : α → ℝ) (value : α) (values : Fin n → α) :
    total f (Fin.cons value values) = f value+total f values := by
  simp only [total,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

theorem expect_succ (n : Nat) (p : Program α) (f : α → ℝ) (g : ℝ → ℝ) :
    (Program.iid (n+1) p).expect (fun values => g (total f values)) =
      p.expect (fun value => (Program.iid n p).expect (fun values => g (f value+total f values))) := by
  rw [Program.iid,Program.expect_bind]
  simp only [Program.expect_map,total_cons]

theorem mean (n : Nat) (p : Program α) (f : α → ℝ) (hc : p.expect f = 0) :
    (Program.iid n p).expect (total f) = 0 := by
  induction n with
  | zero => simp only [Program.iid,Program.expect_pure,total,Fin.sum_univ_zero]
  | succ n ih =>
    rw [show (total f : (Fin (n+1) → α) → ℝ) = fun values => id (total f values) from rfl,
      expect_succ]
    simp only [id_eq,Program.expect_add,Program.expect_const,ih,add_zero,hc]

theorem expect_square_shift (p : Program α) (f : α → ℝ) (a : ℝ) :
    p.expect (fun value => (a+f value)^2) =
      a^2+2*a*p.expect f+p.expect (fun value => (f value)^2) := by
  have he : (fun value => (a+f value)^2) =
      fun value => a^2+(2*a)*f value+(f value)^2 := by funext value; ring
  rw [he,Program.expect_add,Program.expect_add,Program.expect_const,Program.expect_mul]

theorem second (n : Nat) (p : Program α) (f : α → ℝ) (hc : p.expect f = 0) :
    (Program.iid n p).expect (fun values => (total f values)^2) =
      n*p.expect (fun value => (f value)^2) := by
  induction n with
  | zero =>
    simp only [Program.iid,Program.expect_pure,total,Fin.sum_univ_zero,zero_pow (by decide : 2 ≠ 0),
      Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [expect_succ n p f (fun x => x^2)]
    simp_rw [expect_square_shift,mean n p f hc]
    simp only [mul_zero,add_zero,ih,Program.expect_add,Program.expect_const,Nat.cast_add,Nat.cast_one]
    ring

theorem expect_fourth_shift (p : Program α) (f : α → ℝ) (a : ℝ) :
    p.expect (fun value => (a+f value)^4) =
      a^4+4*a^3*p.expect f+6*a^2*p.expect (fun value => (f value)^2)+
        4*a*p.expect (fun value => (f value)^3)+p.expect (fun value => (f value)^4) := by
  have he : (fun value => (a+f value)^4) = fun value =>
      a^4+(4*a^3)*f value+(6*a^2)*(f value)^2+(4*a)*(f value)^3+(f value)^4 := by
    funext value
    ring
  rw [he,Program.expect_add,Program.expect_add,Program.expect_add,Program.expect_add,
    Program.expect_const,Program.expect_mul,Program.expect_mul,Program.expect_mul]

/-- Full fourth moment for any centered finite marginal, including skewed
laws with a nonzero third moment. Subtraction is in the reals. -/
theorem fourth (n : Nat) (p : Program α) (f : α → ℝ) (hc : p.expect f = 0) :
    (Program.iid n p).expect (fun values => (total f values)^4) =
      n*p.expect (fun value => (f value)^4)+
        3*(n : ℝ)*((n : ℝ)-1)*(p.expect (fun value => (f value)^2))^2 := by
  induction n with
  | zero =>
    simp only [Program.iid,Program.expect_pure,total,Fin.sum_univ_zero,zero_pow (by decide : 4 ≠ 0),
      Nat.cast_zero,zero_mul,mul_zero,add_zero]
  | succ n ih =>
    rw [expect_succ n p f (fun x => x^4)]
    simp_rw [expect_fourth_shift,mean n p f hc,second n p f hc]
    simp only [mul_zero,add_zero]
    let v := p.expect (fun value => (f value)^2)
    let c := (Program.iid n p).expect (fun values => (total f values)^3)
    let d := (Program.iid n p).expect (fun values => (total f values)^4)
    have he : (fun value => (f value)^4+6*(f value)^2*(n*v)+4*f value*c+d) =
        fun value => (f value)^4+(6*(n : ℝ)*v)*(f value)^2+(4*c)*f value+d := by
      funext value
      ring
    change p.expect (fun value => (f value)^4+6*(f value)^2*(n*v)+4*f value*c+d) = _
    rw [he,Program.expect_add,Program.expect_add,Program.expect_add,
      Program.expect_mul,Program.expect_mul,Program.expect_const,hc,mul_zero,add_zero]
    change p.expect (fun value => (f value)^4)+6*(n : ℝ)*v*v+d = _
    dsimp only [d]
    rw [ih]
    simp only [Nat.cast_add,Nat.cast_one]
    dsimp only [v]
    ring

end Stochastic.IIDFourth
