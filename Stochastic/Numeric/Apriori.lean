-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Numeric.IEEE
public import Stochastic.Numeric.Mean

@[expose] public section

/-!
# Pre-execution bounds for a native streaming sum

The range condition is determined by the inputs. It proves that every native
addition is finite, then applies FloatLib's Rump summation theorem. The running
algorithm stores one `Float`; it needs no exact-shadow accumulator.
-/

namespace Stochastic.Numeric.IEEE

open FloatLib.Floats.Formats.BinaryInterchange

noncomputable def absSum (values : List Float) : ℝ := (values.map (fun x => |real x|)).sum

theorem absSum_nonneg (values : List Float) : 0 ≤ absSum values := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨value, _, rfl⟩ := List.mem_map.mp hx
  exact abs_nonneg _

@[simp] theorem absSum_nil : absSum [] = 0 := rfl
@[simp] theorem absSum_cons (x : Float) (xs : List Float) : absSum (x :: xs) = |real x| + absSum xs := rfl

def sumFrom (values : List Float) (seed : Float) : Float := values.foldl (· + ·) seed
def sum (values : List Float) : Float := sumFrom values 0.0

theorem add_abs_bound {seed x : Float} (hseed : seed.isFinite = true) (hx : x.isFinite = true)
    (hout : (seed + x).isFinite = true) : |real (seed + x)| ≤ |real seed| + 2 * |real x| := by
  calc
    |real (seed + x)| = |(real (seed + x) - (real seed + real x)) + (real seed + real x)| := by ring_nf
    _ ≤ |real (seed + x) - (real seed + real x)| + |real seed + real x| := abs_add_le _ _
    _ ≤ |real x| + (|real seed| + |real x|) :=
      add_le_add (add_error_le_right hseed hx hout) (abs_add_le _ _)
    _ = _ := by ring

/-- A range certificate for all reachable accumulator states. Unreachable
states and arbitrary nonfinite inputs are not covered by the premise. -/
theorem sumFrom_finite_range (values : List Float) (seed : Float)
    (hseed : seed.isFinite = true) (hinputs : ∀ x ∈ values, x.isFinite = true)
    (hplan : |real seed| + 2 * absSum values ≤ Model.toReal (Model.posMaxFinite FloatFormat.binary64)) :
    (sumFrom values seed).isFinite = true ∧
      |real (sumFrom values seed)| ≤ |real seed| + 2 * absSum values := by
  induction values generalizing seed with
  | nil => exact ⟨hseed, by simp [sumFrom]⟩
  | cons x xs ih =>
    have hx := hinputs x (List.mem_cons_self)
    have htail : ∀ y ∈ xs, y.isFinite = true := fun y hy => hinputs y (List.mem_cons_of_mem x hy)
    have hrange : |real seed + real x| ≤ Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
      apply le_trans (abs_add_le _ _) (le_trans ?_ hplan)
      rw [absSum_cons]
      nlinarith [absSum_nonneg xs, abs_nonneg (real x)]
    have hnext := finite_add hseed hx hrange
    have hm := add_abs_bound hseed hx hnext
    have hrest : |real (seed + x)| + 2 * absSum xs ≤
        Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
      rw [absSum_cons] at hplan
      linarith
    have h := ih (seed + x) hnext htail hrest
    refine ⟨h.1, ?_⟩
    change |real (sumFrom xs (seed + x))| ≤ _
    rw [absSum_cons]
    linarith [h.2]

/-- The native fold and FloatLib's checked model fold agree on every reachable
state admitted by the same range plan. -/
theorem model_sumFrom (values : List Float) (seed : Float)
    (hseed : seed.isFinite = true) (hinputs : ∀ x ∈ values, x.isFinite = true)
    (hplan : |real seed| + 2 * absSum values ≤ Model.toReal (Model.posMaxFinite FloatFormat.binary64)) :
    model (sumFrom values seed) = values.foldl (fun acc x => Model.add acc (model x)) (model seed) := by
  induction values generalizing seed with
  | nil => rfl
  | cons x xs ih =>
    have hx := hinputs x List.mem_cons_self
    have htail : ∀ y ∈ xs, y.isFinite = true := fun y hy => hinputs y (List.mem_cons_of_mem x hy)
    have hrange : |real seed + real x| ≤ Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
      apply le_trans (abs_add_le _ _) (le_trans ?_ hplan)
      rw [absSum_cons]
      nlinarith [absSum_nonneg xs, abs_nonneg (real x)]
    have hnext := finite_add hseed hx hrange
    have hm := add_abs_bound hseed hx hnext
    have hrest : |real (seed + x)| + 2 * absSum xs ≤
        Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
      rw [absSum_cons] at hplan
      linarith
    change model (sumFrom xs (seed + x)) =
      xs.foldl (fun acc x => Model.add acc (model x)) (Model.add (model seed) (model x))
    rw [ih (seed + x) hnext htail hrest, model_add hseed hx]

theorem sum_finite (values : List Float) (hinputs : ∀ x ∈ values, x.isFinite = true)
    (hplan : 2 * absSum values ≤ Model.toReal (Model.posMaxFinite FloatFormat.binary64)) :
    (sum values).isFinite = true :=
  (sumFrom_finite_range values 0.0 finite_zero hinputs (by simpa [real_zero] using hplan)).1

/-- A complete a-priori error bound for the actual native summation algorithm,
with finiteness proved from the inputs instead of assumed of the output. -/
theorem sum_roundoff (values : List Float) (hinputs : ∀ x ∈ values, x.isFinite = true)
    (hplan : 2 * absSum values ≤ Model.toReal (Model.posMaxFinite FloatFormat.binary64)) :
    |real (sum values) - (values.map real).sum| ≤
      (values.length - 1 : Nat) * Model.unitRoundoffAt FloatFormat.binary64 * absSum values := by
  have hmodel := model_sumFrom values 0.0 finite_zero hinputs (by simpa [real_zero] using hplan)
  have hfinite : Model.isFinite
      (values.foldl (fun acc x => Model.add acc (model x)) (model 0.0)) = true := by
    rw [← hmodel, finite_model]
    exact sum_finite values hinputs hplan
  have h := Model.abs_toReal_foldl_add_sub_le (l := values) (term := model) (seed := model 0.0)
    (by decide) real_zero hfinite
  rw [← hmodel] at h
  exact h

theorem absSum_le (values : List Float) (R : ℝ) (hinputs : ∀ x ∈ values, |real x| ≤ R) :
    absSum values ≤ (values.length : ℝ) * R := by
  induction values with
  | nil => simp
  | cons x xs ih =>
    have hx := hinputs x List.mem_cons_self
    have htail := ih (fun y hy => hinputs y (List.mem_cons_of_mem x hy))
    simp only [absSum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- A count-and-range plan avoids inspecting the intermediate sum or running a
second accumulator. It applies to every sequence meeting the input bound. -/
theorem sum_roundoff_of_range (values : List Float) (R : ℝ)
    (hfinite : ∀ x ∈ values, x.isFinite = true) (hrange : ∀ x ∈ values, |real x| ≤ R)
    (hplan : 2 * (values.length : ℝ) * R ≤ Model.toReal (Model.posMaxFinite FloatFormat.binary64)) :
    (sum values).isFinite = true ∧
      |real (sum values) - (values.map real).sum| ≤
        (values.length - 1 : Nat) * Model.unitRoundoffAt FloatFormat.binary64 *
          (values.length : ℝ) * R := by
  have habs := absSum_le values R hrange
  have hp : 2 * absSum values ≤ Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
    nlinarith
  refine ⟨sum_finite values hfinite hp, (sum_roundoff values hfinite hp).trans ?_⟩
  have hu := (Model.unitRoundoffAt_pos FloatFormat.binary64).le
  have hm := mul_le_mul_of_nonneg_left habs
    (mul_nonneg (Nat.cast_nonneg (values.length - 1)) hu)
  simpa only [mul_assoc] using hm

/-- Native streaming mean with an exactly represented, preflight-checked
count. The loop stores a single binary64 accumulator. -/
def mean (values : List Float) (count : Budget.Count values.length) : Float :=
  sum values / count.floating

/-- All operations are finite under a count-and-range input plan. This is an
a-priori guarantee for every admitted sequence, including cancellation and
subnormal results, rather than a bound conditional on successful execution. -/
theorem mean_roundoff_of_range (values : List Float) (hn : 0 < values.length)
    (count : Budget.Count values.length) (R : ℝ) (hR : 0 ≤ R)
    (hfinite : ∀ x ∈ values, x.isFinite = true) (hrange : ∀ x ∈ values, |real x| ≤ R)
    (hplan : 2 * (values.length : ℝ) * R ≤ Model.toReal (Model.posMaxFinite FloatFormat.binary64)) :
    (mean values count).isFinite = true ∧
      |real (mean values count) - (values.map real).sum / (values.length : ℝ)| ≤
        ((values.length : ℝ) + 1) * Model.unitRoundoffAt FloatFormat.binary64 * R +
          Model.underflowErrorAt FloatFormat.binary64 := by
  have hnR : (0 : ℝ) < values.length := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ values.length := by exact_mod_cast hn
  have hcount : real count.floating = (values.length : ℝ) := by
    simpa using real_of_decode count.decoding
  have hc := finite_of_decode count.decoding
  have habs := absSum_le values R hrange
  have hp : 2 * absSum values ≤ Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
    nlinarith
  have hs := sumFrom_finite_range values 0.0 finite_zero hfinite
    (by simpa [real_zero] using hp)
  have hsabs : |real (sum values)| ≤ 2 * (values.length : ℝ) * R := by
    have hs' : |real (sum values)| ≤ 2 * absSum values := by
      simpa only [sum, real_zero, abs_zero, zero_add] using hs.2
    exact hs'.trans (by nlinarith)
  have hquot : |real (sum values) / (values.length : ℝ)| ≤ 2 * R := by
    rw [abs_div, abs_of_pos hnR]
    apply (div_le_iff₀ hnR).mpr
    nlinarith
  have hquotRange : |real (sum values) / real count.floating| ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
    rw [hcount]
    apply hquot.trans (le_trans ?_ hplan)
    nlinarith
  have hout := finite_div hs.1 hc (by rw [hcount]; exact hnR.ne') hquotRange
  refine ⟨hout, ?_⟩
  have hd := div_roundoff hs.1 hc hout
  rw [hcount] at hd
  have he := (sum_roundoff_of_range values R hfinite hrange hplan).2
  have hediv : |real (sum values) / (values.length : ℝ) -
      (values.map real).sum / (values.length : ℝ)| ≤
      ((values.length : ℝ) - 1) * Model.unitRoundoffAt FloatFormat.binary64 * R := by
    rw [← sub_div, abs_div, abs_of_pos hnR]
    apply (div_le_iff₀ hnR).mpr
    have hnsub : ((values.length - 1 : Nat) : ℝ) = (values.length : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hnsub] at he
    nlinarith [he]
  have hu := (Model.unitRoundoffAt_pos FloatFormat.binary64).le
  have ht := abs_sub_le (real (mean values count))
    (real (sum values) / (values.length : ℝ)) ((values.map real).sum / (values.length : ℝ))
  change |real (mean values count) - _| ≤ _
  change |real (mean values count) - real (sum values) / (values.length : ℝ)| ≤
    Model.unitRoundoffAt FloatFormat.binary64 * |real (sum values) / (values.length : ℝ)| +
      Model.underflowErrorAt FloatFormat.binary64 at hd
  calc
    _ ≤ _ := ht
    _ ≤ (Model.unitRoundoffAt FloatFormat.binary64 * (2 * R) +
        Model.underflowErrorAt FloatFormat.binary64) +
        ((values.length : ℝ) - 1) * Model.unitRoundoffAt FloatFormat.binary64 * R :=
      add_le_add (hd.trans (add_le_add (mul_le_mul_of_nonneg_left hquot hu) le_rfl)) hediv
    _ = _ := by ring

end Stochastic.Numeric.IEEE
