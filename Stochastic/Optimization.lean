-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Expectation
public import Stochastic.IID
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace Stochastic.Optimization

open scoped BigOperators

variable {α β γ δ : Type*}

/-- Forward state threading avoids constructing nested append continuations.
Only the remaining horizon and current state survive each native update. -/
def iterateFrom (oracle : Nat → α → Program β) (step : Nat → α → β → α) :
    Nat → Nat → α → Program α
  | 0, _k, initial => .pure initial
  | n+1, k, initial => (oracle k initial).bind
      (fun g => iterateFrom oracle step n (k+1) (step k initial g))

theorem iterateFrom_add (oracle : Nat → α → Program β) (step : Nat → α → β → α)
    (n m k : Nat) (initial : α) :
    iterateFrom oracle step (n+m) k initial =
      (iterateFrom oracle step n k initial).bind
        (fun x => iterateFrom oracle step m (k+n) x) := by
  induction n generalizing k initial with
  | zero => simp only [Nat.zero_add, Nat.add_zero, iterateFrom, Program.pure_bind]
  | succ n ih =>
      simp only [Nat.succ_add, iterateFrom, Program.bind_assoc]
      congr 1
      funext g
      simpa only [show k+1+n = k+(n+1) by omega] using ih (k+1) (step k initial g)

/-- The oracle may depend on the time and current state. The analysis is of
this executable code with forward state threading. -/
def iterate (oracle : Nat → α → Program β) (step : Nat → α → β → α)
    (n : Nat) (initial : α) : Program α := iterateFrom oracle step n 0 initial

@[simp] theorem iterate_zero (oracle : Nat → α → Program β) (step : Nat → α → β → α)
    (initial : α) : iterate oracle step 0 initial = Program.pure initial := rfl

/-- Appending a step is an equality of program syntax, used for the drift
proofs without imposing a costly append-based native implementation. -/
theorem iterate_succ (oracle : Nat → α → Program β) (step : Nat → α → β → α)
    (n : Nat) (initial : α) :
    iterate oracle step (n+1) initial =
      (iterate oracle step n initial).bind (fun x => (oracle n x).map (step n x)) := by
  unfold iterate
  rw [iterateFrom_add oracle step n 1 0 initial]
  simp only [Nat.zero_add, iterateFrom, Program.map]

def randomIterate (oracle : Nat → α → Program β) (step : Nat → α → β → α)
    (n : Nat) (hn : 0 < n) (initial : α) : Program α :=
  (Program.uniform n hn).bind (fun i => iterate oracle step i.val initial)

/-- A numerical interpretation must preserve the oracle and actual update.
An arbitrary replacement of the gradient or a changed branch is not accepted. -/
theorem iterate_map (oracle : Nat → α → Program β) (step : Nat → α → β → α)
    (oracle' : Nat → γ → Program δ) (step' : Nat → γ → δ → γ)
    (state : α → γ) (gradient : β → δ)
    (horacle : ∀ k x, (oracle k x).map gradient = oracle' k (state x))
    (hstep : ∀ k x g, state (step k x g) = step' k (state x) (gradient g))
    (n : Nat) (initial : α) :
    (iterate oracle step n initial).map state = iterate oracle' step' n (state initial) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iterate_succ, Program.map_bind, Program.map_comp]
    have hs (x : α) : (oracle n x).map (state ∘ step n x) =
        (oracle' n (state x)).map (step' n (state x)) := by
      rw [← horacle n x, Program.map_comp]
      congr 1
      funext g
      exact hstep n x g
    simp only [hs]
    calc
      _ = ((iterate oracle step n initial).map state).bind
          (fun x => (oracle' n x).map (step' n x)) := (Program.bind_map _ _ _).symm
      _ = _ := by rw [ih]

theorem randomIterate_map (oracle : Nat → α → Program β) (step : Nat → α → β → α)
    (oracle' : Nat → γ → Program δ) (step' : Nat → γ → δ → γ)
    (state : α → γ) (gradient : β → δ)
    (horacle : ∀ k x, (oracle k x).map gradient = oracle' k (state x))
    (hstep : ∀ k x g, state (step k x g) = step' k (state x) (gradient g))
    (n : Nat) (hn : 0 < n) (initial : α) :
    (randomIterate oracle step n hn initial).map state =
      randomIterate oracle' step' n hn (state initial) := by
  simp only [randomIterate, Program.map_bind]
  congr 1
  funext i
  exact iterate_map oracle step oracle' step' state gradient horacle hstep i.val initial

section Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def step (rate : Nat → ℝ) (k : Nat) (x g : E) : E := x - rate k • g

theorem distance_update (x g u : E) (η : ℝ) :
    ‖(x - η • g) - u‖^2 = ‖x-u‖^2 - 2*η*inner ℝ g (x-u) + η^2*‖g‖^2 := by
  rw [show (x - η • g) - u = (x-u) - η • g by abel, norm_sub_sq_real]
  simp only [real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [real_inner_comm (x-u) g]
  ring

/-- A finite, possibly adaptive stochastic subgradient oracle. The moment
conditions are facts about the executable `Program`, at every state.
The subgradient condition covers nonsmooth convex objectives in any real
inner-product space. -/
structure ConvexOracle (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  objective : E → ℝ
  oracle : Nat → E → Program E
  gradient : E → E
  moment : ℝ
  moment_nonneg : 0 ≤ moment
  unbiased : ∀ k x, (oracle k x).expect id = gradient x
  subgradient : ∀ x u, objective x - objective u ≤ inner ℝ (gradient x) (x-u)
  second_moment : ∀ k x, (oracle k x).expect (fun g => ‖g‖^2) ≤ moment

namespace ConvexOracle

noncomputable def run (model : ConvexOracle E) (rate : Nat → ℝ) (n : Nat) (initial : E) :
    Program E := iterate model.oracle (step rate) n initial

noncomputable def risk (model : ConvexOracle E) (rate : Nat → ℝ) (initial u : E) (n : Nat) : ℝ :=
  (model.run rate n initial).expect (fun x => model.objective x - model.objective u)

noncomputable def distance (model : ConvexOracle E) (rate : Nat → ℝ) (initial u : E) (n : Nat) : ℝ :=
  (model.run rate n initial).expect (fun x => ‖x-u‖^2)

theorem one_step (model : ConvexOracle E) (k : Nat) (x u : E) (η : ℝ) (hη : 0 ≤ η) :
    (model.oracle k x).expect (fun g => ‖(x - η • g) - u‖^2) ≤
      ‖x-u‖^2 - 2*η*(model.objective x - model.objective u) + η^2*model.moment := by
  simp_rw [distance_update]
  rw [Program.expect_add, Program.expect_sub, Program.expect_const,
    Program.expect_mul, Program.expect_mul, Program.expect_inner_right]
  change ‖x-u‖^2 - 2*η*inner ℝ ((model.oracle k x).expect id) (x-u) +
    η^2*(model.oracle k x).expect (fun g => ‖g‖^2) ≤ _
  rw [model.unbiased]
  have hg := mul_le_mul_of_nonneg_left (model.subgradient x u)
    (show (0 : ℝ) ≤ 2*η by positivity)
  have hm := mul_le_mul_of_nonneg_left (model.second_moment k x) (sq_nonneg η)
  linarith

theorem distance_step (model : ConvexOracle E) (rate : Nat → ℝ) (hrate : ∀ k, 0 ≤ rate k)
    (initial u : E) (n : Nat) :
    model.distance rate initial u (n+1) ≤ model.distance rate initial u n -
      2*rate n*model.risk rate initial u n + (rate n)^2*model.moment := by
  unfold distance risk run
  simp only [iterate_succ, Program.expect_bind, Program.expect_map, step]
  apply (Program.expect_mono _ (fun x => model.one_step n x u (rate n) (hrate n))).trans_eq
  rw [Program.expect_add, Program.expect_sub, Program.expect_const, Program.expect_mul]

/-- The weighted finite-horizon regret bound permits arbitrary nonnegative
step schedules and state-dependent finite sampling. -/
theorem weighted_regret (model : ConvexOracle E) (rate : Nat → ℝ) (hrate : ∀ k, 0 ≤ rate k)
    (initial u : E) (N : Nat) :
    (∑ k ∈ Finset.range N, 2*rate k*model.risk rate initial u k) ≤
      ‖initial-u‖^2 + model.moment * ∑ k ∈ Finset.range N, (rate k)^2 := by
  have htel : ∀ N, (∑ k ∈ Finset.range N, 2*rate k*model.risk rate initial u k) ≤
      ‖initial-u‖^2 - model.distance rate initial u N +
        model.moment * ∑ k ∈ Finset.range N, (rate k)^2 := by
    intro N
    induction N with
    | zero => simp [distance, run]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hs := model.distance_step rate hrate initial u N
      nlinarith
  have hd : 0 ≤ model.distance rate initial u N :=
    Program.expect_nonneg _ (fun _ => sq_nonneg _)
  linarith [htel N]

theorem random_iterate_rate (model : ConvexOracle E) (η : ℝ) (hη : 0 < η)
    (initial u : E) (N : Nat) (hN : 0 < N) :
    (randomIterate model.oracle (step (fun _ => η)) N hN initial).expect
      (fun x => model.objective x - model.objective u) ≤
        ‖initial-u‖^2 / (2*η*(N : ℝ)) + η*model.moment/2 := by
  have h := model.weighted_regret (fun _ => η) (fun _ => hη.le) initial u N
  simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  have he : (randomIterate model.oracle (step (fun _ => η)) N hN initial).expect
      (fun x => model.objective x - model.objective u) =
        (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, model.risk (fun _ => η) initial u k := by
    simp only [randomIterate, Program.expect_bind, Program.uniform, Program.expect_draw,
      Program.expect_pure, smul_eq_mul, risk, run]
    exact congrArg (fun total : ℝ => (N : ℝ)⁻¹ * total)
      (Fin.sum_univ_eq_sum_range (fun k => (iterate model.oracle
        (step (fun _ => η)) k initial).expect
          (fun x => model.objective x - model.objective u)) N)
  rw [he]
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  apply (mul_le_mul_iff_of_pos_right (show (0:ℝ) < 2*η*(N:ℝ) by positivity)).mp
  have heq : ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, model.risk (fun _ => η) initial u k) *
      (2*η*(N : ℝ)) = 2*η*∑ k ∈ Finset.range N, model.risk (fun _ => η) initial u k := by
    field_simp
  rw [heq]
  calc
    _ ≤ ‖initial-u‖^2 + model.moment * ((N : ℝ) * η^2) := h
    _ = (‖initial-u‖^2 / (2*η*(N : ℝ)) + η*model.moment/2) * (2*η*(N : ℝ)) := by
      field_simp

end ConvexOracle

end Analysis

end Stochastic.Optimization
