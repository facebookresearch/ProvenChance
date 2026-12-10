-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Optimization.Stability
public import Stochastic.Numeric.Rounding
public import Stochastic.Sampling.GaussianFloat
public import Stochastic.Sampling.Adaptive
public import Stochastic.Sampling.Loop

@[expose] public section

namespace Stochastic.Optimization.GaussianExecution

open MeasureTheory ProbabilityTheory
open Numeric.Budget

def gradientValue (plan : Plan) (state : Value) : Option Value :=
  let denominator := 1.0 + state.floating*state.floating
  finish plan (2.0*state.floating/(denominator*denominator))
    (Nonconvex.rationalGradient state.represented) (2*state.radius+plan.allowance)
    (by linarith [state.nonneg, plan.nonneg])

theorem gradientValue_related (plan : Plan) (state result : Value) (x : ℝ)
    (hs : state.Related x) (h : gradientValue plan state = some result) :
    result.Related (Nonconvex.gradient x) := by
  obtain ⟨he, hr, _⟩ := finish_sound plan _ _ _ _ result h
  have heR : |(result.represented : ℝ)-Nonconvex.gradient state.represented| ≤
      (plan.allowance : ℝ) := by
    rw [← Nonconvex.gradient_cast]
    exact_mod_cast he
  have hg := Nonconvex.gradient_lipschitz state.represented x
  unfold Value.Related at hs ⊢
  rw [hr]
  push_cast
  linarith [abs_sub_le (result.represented : ℝ)
    (Nonconvex.gradient state.represented) (Nonconvex.gradient x)]

def rationalRate (η : ℚ) (n : Nat) (initial state : ℚ) : ℚ :=
  η / (((n : ℚ)+1)*(1+min 1 |state-initial|))

theorem rationalRate_cast (η : ℚ) (n : Nat) (initial state : ℚ) :
    (rationalRate η n initial state : ℝ) =
      GaussianOptimization.adaptiveRate η n initial state := by
  simp only [rationalRate, GaussianOptimization.adaptiveRate, Rat.cast_div, Rat.cast_mul,
    Rat.cast_add, Rat.cast_natCast, Rat.cast_one, Rat.cast_min, Rat.cast_abs, Rat.cast_sub]

def rateValue (plan : Plan) (η : Input.Number) (hη : 0 ≤ η.rational)
    (n : Nat) (initial state : Value) : Option Value :=
  finish plan
    (η.floating / ((n.toFloat+1.0)*(1.0+min 1.0 (state.floating-initial.floating).abs)))
    (rationalRate η.rational n initial.represented state.represented)
    (η.rational/((n : ℚ)+1)*(initial.radius+state.radius)+plan.allowance)
    (by have hi := initial.nonneg; have hs := state.nonneg; have hp := plan.nonneg; positivity)

theorem rateValue_related (plan : Plan) (η : Input.Number) (hη : 0 ≤ η.rational)
    (n : Nat) (initial state result : Value) (u x : ℝ)
    (hi : initial.Related u) (hs : state.Related x)
    (h : rateValue plan η hη n initial state = some result) :
    result.Related (GaussianOptimization.adaptiveRate η.rational n u x) := by
  obtain ⟨he, hr, _⟩ := finish_sound plan _ _ _ _ result h
  have heR : |(result.represented : ℝ)-GaussianOptimization.adaptiveRate η.rational n
      initial.represented state.represented| ≤ (plan.allowance : ℝ) := by
    rw [← rationalRate_cast]
    exact_mod_cast he
  have ht := GaussianOptimization.adaptiveRate_error η.rational (Rat.cast_nonneg.mpr hη) n
    initial.represented u state.represented x
  have hp : 0 ≤ (η.rational : ℝ)/((n : ℝ)+1) := by positivity
  have hb := mul_le_mul_of_nonneg_left (add_le_add hs hi) hp
  unfold Value.Related
  rw [hr]
  push_cast
  linarith [abs_sub_le (result.represented : ℝ)
    (GaussianOptimization.adaptiveRate η.rational n initial.represented state.represented)
    (GaussianOptimization.adaptiveRate η.rational n u x)]

def noiseValue (plan : Plan) (radius : ℚ) (hr : 0 ≤ radius) (q : ℚ) : Option Value :=
  finish plan (GaussianFloat.rationalToFloat q) q (radius+plan.allowance) (add_nonneg hr plan.nonneg)

theorem noiseValue_related (plan : Plan) (radius : ℚ) (hr : 0 ≤ radius)
    (q : ℚ) (z : ℝ) (hz : |(q : ℝ)-z| ≤ (radius : ℝ)) (result : Value)
    (h : noiseValue plan radius hr q = some result) : result.Related z := by
  obtain ⟨he, heq, _⟩ := finish_sound plan _ _ _ _ result h
  have heR : |(result.represented : ℝ)-(q : ℝ)| ≤ (plan.allowance : ℝ) := by exact_mod_cast he
  unfold Value.Related
  rw [heq]
  push_cast
  linarith [abs_sub_le (result.represented : ℝ) (q : ℝ) z]

abbrev NativeState := Option (Value × Value)

instance : MeasurableSpace NativeState := ⊤
instance : DiscreteMeasurableSpace NativeState := ⟨fun _ => trivial⟩

noncomputable def related (ideal : ℝ × ℝ) (native : NativeState) : Prop :=
  ∀ first state, native = some (first,state) → first.Related ideal.1 ∧ state.Related ideal.2

def represented : NativeState → ℚ × ℚ
  | none => (0,0)
  | some (first,state) => (first.represented,state.represented)

def radii : NativeState → ℚ × ℚ
  | none => (0,0)
  | some (first,state) => (first.radius,state.radius)

theorem related_iff (ideal : ℝ × ℝ) (native : NativeState) :
    related ideal native ↔ native = none ∨
      (|(represented native).1-ideal.1| ≤ (radii native).1 ∧
        |(represented native).2-ideal.2| ≤ (radii native).2) := by
  cases native with
  | none => simp [related]
  | some pair => rcases pair with ⟨first,state⟩; simp [related, represented, radii, Value.Related]

theorem related_measurable : MeasurableSet {xy : (ℝ × ℝ) × NativeState | related xy.1 xy.2} := by
  simp only [related_iff]
  have hd1 : Measurable (fun s : NativeState => ((represented s).1 : ℝ)) := Measurable.of_discrete
  have hd2 : Measurable (fun s : NativeState => ((represented s).2 : ℝ)) := Measurable.of_discrete
  have hr1 : Measurable (fun s : NativeState => ((radii s).1 : ℝ)) := Measurable.of_discrete
  have hr2 : Measurable (fun s : NativeState => ((radii s).2 : ℝ)) := Measurable.of_discrete
  have hn : MeasurableSet {xy : (ℝ × ℝ) × NativeState | xy.2 = none} :=
    (MeasurableSet.singleton none).preimage measurable_snd
  have h1 : MeasurableSet {xy : (ℝ × ℝ) × NativeState |
      |((represented xy.2).1 : ℝ)-xy.1.1| ≤ (radii xy.2).1} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have h2 : MeasurableSet {xy : (ℝ × ℝ) × NativeState |
      |((represented xy.2).2 : ℝ)-xy.1.2| ≤ (radii xy.2).2} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  exact hn.union (h1.inter h2)

noncomputable def idealStep (η σ : ℝ) (n : Nat) (state : ℝ × ℝ) (z : ℝ) : ℝ × ℝ :=
  (state.1, state.2-GaussianOptimization.adaptiveRate η n state.1 state.2*
    (Nonconvex.gradient state.2+σ*z))

/-- Every arithmetic guard checks the actual binary64 result. The state
radius is widened to a fixed grid after each step, keeping native work bounded
without retaining a rational reference trajectory. Failure is absorbing. -/
def nativeStep (plan : Plan) (denominator : Nat) (hd : 0 < denominator)
    (η : Input.Number) (hη : 0 ≤ η.rational) (σ : Value) (radius : ℚ) (hr : 0 ≤ radius)
    (n : Nat) (state : NativeState) (noise : Option ℚ) : NativeState := do
  let (initial, current) ← state
  let q ← noise
  let gradient ← gradientValue plan current
  let rate ← rateValue plan η hη n initial current
  let z ← noiseValue plan radius hr q
  let scaled ← Numeric.Budget.mul plan σ z
  let oracle ← Numeric.Budget.add plan gradient scaled
  let update ← Numeric.Budget.mul plan rate oracle
  let next ← Numeric.Budget.sub plan current update
  return (initial, next.round denominator hd)

theorem nativeStep_related (plan : Plan) (denominator : Nat) (hd : 0 < denominator)
    (η : Input.Number) (hη : 0 ≤ η.rational) (σ : Value) (scale : ℝ) (hσ : σ.Related scale)
    (radius : ℚ) (hr : 0 ≤ radius) (n : Nat) (a : ℝ × ℝ) (b : NativeState)
    (z : ℝ) (q : Option ℚ) (hab : related a b)
    (hq : ∀ value : ℚ, q = some value → |(value : ℝ)-z| ≤ (radius : ℝ)) :
    related (idealStep η.rational scale n a z)
      (nativeStep plan denominator hd η hη σ radius hr n b q) := by
  intro first last hout
  unfold nativeStep at hout
  cases b with
  | none => contradiction
  | some pair =>
    rcases pair with ⟨initial, current⟩
    obtain ⟨hi, hc⟩ := hab initial current rfl
    cases q with
    | none => contradiction
    | some value =>
      change (gradientValue plan current).bind (fun gradient =>
        (rateValue plan η hη n initial current).bind (fun rate =>
          (noiseValue plan radius hr value).bind (fun zv =>
            (Numeric.Budget.mul plan σ zv).bind (fun scaled =>
              (Numeric.Budget.add plan gradient scaled).bind (fun oracle =>
                (Numeric.Budget.mul plan rate oracle).bind (fun update =>
                  (Numeric.Budget.sub plan current update).bind (fun next =>
                    some (initial, next.round denominator hd)))))))) = some (first,last) at hout
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at hout
      obtain ⟨gradient, hg, rate, hrate, zv, hz, scaled, hscaled, oracle, horacle,
        update, hupdate, next, hnext, heq⟩ := hout
      have hfirst := congrArg Prod.fst heq
      have hlast := congrArg Prod.snd heq
      dsimp at hfirst hlast
      subst first
      subst last
      refine ⟨hi, (Value.round_related next denominator hd _ ?_)⟩
      exact Numeric.Budget.sub_related plan current update next a.2 _ hc
        (Numeric.Budget.mul_related plan rate oracle update _ _
          (rateValue_related plan η hη n initial current rate a.1 a.2 hi hc hrate)
          (Numeric.Budget.add_related plan gradient scaled oracle _ _
            (gradientValue_related plan current gradient a.2 hc hg)
            (Numeric.Budget.mul_related plan σ zv scaled scale z hσ
              (noiseValue_related plan radius hr value z (hq value rfl) zv hz) hscaled) horacle)
          hupdate) hnext

@[fun_prop] theorem idealStep_measurable (η σ : ℝ) (n : Nat) (state : ℝ × ℝ) :
    Measurable (idealStep η σ n state) := by
  unfold idealStep
  fun_prop

@[fun_prop] theorem idealStep_joint_measurable (η σ : ℝ) (n : Nat) :
    Measurable (fun az : (ℝ × ℝ) × ℝ => idealStep η σ n az.1 az.2) := by
  unfold idealStep GaussianOptimization.adaptiveRate Nonconvex.gradient
  fun_prop

noncomputable def idealNext (η σ : ℝ) (n : Nat) (state : ℝ × ℝ) : Probability (ℝ × ℝ) :=
  (Probability.normal 0 1).map (idealStep η σ n state) (idealStep_measurable η σ n state)

@[fun_prop] theorem idealNext_measurable (η σ : ℝ) (n : Nat) :
    Measurable (fun state => (idealNext η σ n state).measure) :=
  Probability.measurable_map_param (fun _ => Probability.normal 0 1) (idealStep η σ n)
    (idealStep_measurable η σ n) measurable_const (idealStep_joint_measurable η σ n)

/-- Certified fresh standard-normal noise drives the same history-dependent
update on both sides of a conditional coupling. Actual IEEE guards and their
propagated radii remain in the executable field. -/
@[macro_inline] def continuation (plan : Plan) (denominator : Nat) (hd : 0 < denominator)
    (η : Input.Number) (hη : 0 ≤ η.rational) (σ : Value) (scale : ℝ) (hσ : σ.Related scale)
    (radius : ℚ) (hr : 0 ≤ radius) (n : Nat)
    (noise : Sampler (Probability.normal 0 1)
      (fun z q => ∀ value : ℚ, q = some value → |(value : ℝ)-z| ≤ (radius : ℝ))) :
    Sampler.Continuation (idealNext η.rational scale n) related related :=
  Sampler.Continuation.fromNoise noise (idealStep η.rational scale n)
    (nativeStep plan denominator hd η hη σ radius hr n)
    (idealStep_measurable η.rational scale n) (fun _ => Measurable.of_discrete)
    (idealStep_joint_measurable η.rational scale n)
    (measurable_from_prod_countable_left (fun _ => Measurable.of_discrete))
    related related_measurable (nativeStep_related plan denominator hd η hη σ scale hσ radius hr n)

/-- The sampler's real update has exactly the continuous Gaussian gradient
kernel analyzed by the optimization theorems, including zero or negative
noise scale and the clipped history-dependent rate. -/
theorem idealNext_kernel (η : ℝ) (hη : 0 ≤ η) (scale : ℝ) (n : Nat) (h : History ℝ n) :
    ((idealNext η scale n (GaussianOptimization.first n h, current n h)).measure).map Prod.snd =
      ((GaussianOptimization.model ⟨scale^2, sq_nonneg scale⟩).stateStep
        (GaussianOptimization.historyRate η hη) n).kernel h := by
  rw [idealNext, Probability.map_measure, Measure.map_map measurable_snd
    (idealStep_measurable η scale n _), GradientKernel.stateStep_apply]
  change (gaussianReal 0 1).map _ =
    (gaussianReal (Nonconvex.gradient (current n h)) ⟨scale^2, sq_nonneg scale⟩).map _
  rw [← GaussianFloat.affine_law, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

@[macro_inline] def initialSampler (initial : Value) (u : ℝ) (hi : initial.Related u) :
    Sampler (Probability.pure (u,u)) related :=
  Sampler.constant related (some (initial,initial)) related_measurable (by
    rw [Probability.pure_measure, ae_dirac_eq, Filter.eventually_pure]
    simpa [related] using And.intro hi hi)

/-- The complete executable algorithm carries a coupling to its continuous
finite-horizon law. Its program uses forward state threading and a fixed
rational radius grid, without an exact nonlinear reference trajectory. -/
@[macro_inline] def sampler (plan : Plan) (denominator : Nat) (hd : 0 < denominator)
    (η : Input.Number) (hη : 0 ≤ η.rational) (σ : Value) (scale : ℝ) (hσ : σ.Related scale)
    (radius : ℚ) (hr : 0 ≤ radius) (initial : Value) (u : ℝ) (hi : initial.Related u)
    (noise : Sampler (Probability.normal 0 1)
      (fun z q => ∀ value : ℚ, q = some value → |(value : ℝ)-z| ≤ (radius : ℝ))) (n : Nat) :
    Sampler (Sampler.iterateLaw (idealNext η.rational scale)
      (idealNext_measurable η.rational scale) (Probability.pure (u,u)) n) related :=
  Sampler.iterate (idealNext η.rational scale) (idealNext_measurable η.rational scale)
    (Probability.pure (u,u)) related (initialSampler initial u hi)
    (fun k => continuation plan denominator hd η hη σ scale hσ radius hr k noise) n

end Stochastic.Optimization.GaussianExecution
