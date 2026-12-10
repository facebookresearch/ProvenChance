-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Statistics.EvenStitch
public import Stochastic.Randomness.NativeAnytime
public import Stochastic.Randomness.NativeConfidence

@[expose] public section

/-! Forward Float mean estimation under the actual GF(2^32) polynomial key. Input/count preflight bounds numerical error at every prefix for every complete key, and even-moment transfer gives simultaneous and stopped-output coverage. -/

open MeasureTheory
open scoped BigOperators ENNReal

namespace Stochastic.NativeEven

set_option maxHeartbeats 2000000

abbrev State := NativeAnytime.State
abbrev Rule := NativeAnytime.Rule
abbrev initial := NativeAnytime.initial

variable {M : Nat} {input : Fin M → Input.Number}

structure Plan (profile : Numeric.InputProfile input) (N : Nat) : Type where
  positive : 0 < N
  field_horizon : N ≤ BinaryGenerator.cardinal
  count_decoding : ∀ i : Fin N, Numeric.rationalValue (i.val+1).toFloat = some ((i.val+1 : Nat) : ℚ)
  overflow_bound : 2 * (N : ℚ) * profile.range ≤ Numeric.IEEE.maxFinite

def Plan.checked (profile : Numeric.InputProfile input) (N : Nat) : Option (Plan profile N) :=
  if hn : 0 < N then
    if hp : N ≤ BinaryGenerator.cardinal then
      if ho : 2*(N : ℚ)*profile.range ≤ Numeric.IEEE.maxFinite then
        if hd : ∀ i : Fin N, Numeric.rationalValue (i.val+1).toFloat = some ((i.val+1 : Nat) : ℚ) then
          some ⟨hn, hp, hd, ho⟩
        else none
      else none
    else none
  else none

def Plan.numerical {profile : Numeric.InputProfile input} {N : Nat} (plan : Plan profile N)
    (n : Nat) (hn : 0 < n) (hnN : n ≤ N) : Numeric.IEEE.MeanPlan n where
  positive := hn
  range := profile.range
  range_nonneg := profile.range_nonneg
  conversion := profile.conversion
  conversion_nonneg := profile.conversion_nonneg
  count_decoding := by
    have h := plan.count_decoding ⟨n-1, by omega⟩
    simpa only [Nat.sub_add_cancel hn] using h
  overflow_bound := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnN) (by norm_num : (0 : ℚ) ≤ 2))
    profile.range_nonneg).trans plan.overflow_bound

def coefficients {W : Nat} (source : EntropyVector.Words W) :
    Vector (Fin BinaryGenerator.cardinal) (W*2) := Vector.ofFn (BinaryGenerator.wordEquiv W source)

def counter {W : Nat} (source : EntropyVector.Words W) :
    Fin BinaryGenerator.cardinal → Fin BinaryGenerator.cardinal :=
  let values := coefficients source
  BinaryGenerator.index (fun i : Fin (W*2) => values[i.val])

theorem counter_eq {W : Nat} (source : EntropyVector.Words W) (point : Fin BinaryGenerator.cardinal) :
    counter source point = BinaryGenerator.seededIndex source point := by
  simp only [counter,coefficients,Vector.getElem_ofFn,BinaryGenerator.seededIndex]

def biasAllowance (profile : Numeric.InputProfile input) : ℚ :=
  2*(M : ℚ)*NativeAnytime.statRange profile/BinaryGenerator.cardinal

def radius (profile : Numeric.InputProfile input) (m D n : Nat) : ℚ :=
  EvenStitch.radius (NativeAnytime.statRange profile) m D n+
    NativeAnytime.numericalRadius profile n+biasAllowance profile

def estimate {W : Nat} (n : Nat) (hnp : n ≤ BinaryGenerator.cardinal)
    (data : Fin BinaryGenerator.cardinal → Numeric.Budget.Value) (source : EntropyVector.Words W) : Float :=
  CounterFold.evaluate MeanOps.floating n hnp (fun i => (data i).floating) (counter source)

def step (data : Fin BinaryGenerator.cardinal → Numeric.Budget.Value) (state : State)
    (index : Fin BinaryGenerator.cardinal) : State := ⟨state.count+1,state.total+(data index).floating⟩

def done (profile : Numeric.InputProfile input) (m D : Nat) (rule : Rule) (state : State) : Bool :=
  if state.count = 0 then false else
    match rule with
    | .precision epsilon => decide (radius profile m D state.count ≤ epsilon)
    | .sign => decide (radius profile m D state.count < |Numeric.IEEE.observed state.mean|)
    | .horizon => false

def run {W : Nat} {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hM : 0 < M) (m D : Nat) (rule : Rule) (source : EntropyVector.Words W) : Stopped State :=
  CounterFold.scan (step (Residue.expand hM profile.values)) (done profile m D rule)
    (counter source) N 0 (by simpa only [Nat.zero_add] using plan.field_horizon) initial

theorem fold_count (data : Fin BinaryGenerator.cardinal → Numeric.Budget.Value)
    (keys : Fin BinaryGenerator.cardinal → Fin BinaryGenerator.cardinal) (n offset : Nat)
    (h : offset+n ≤ BinaryGenerator.cardinal) (state : State) :
    (CounterFold.fold (step data) keys n offset h state).count = state.count+n := by
  induction n generalizing offset state with
  | zero => simp only [CounterFold.fold,Nat.add_zero]
  | succ n ih =>
    simp only [CounterFold.fold,ih,step]
    omega

theorem fold_total (data : Fin BinaryGenerator.cardinal → Numeric.Budget.Value)
    (keys : Fin BinaryGenerator.cardinal → Fin BinaryGenerator.cardinal) (n offset : Nat)
    (h : offset+n ≤ BinaryGenerator.cardinal) (state : State) :
    (CounterFold.fold (step data) keys n offset h state).total =
      CounterFold.fold (fun total i => total+(data i).floating) keys n offset h state.total :=
  CounterFold.fold_hom (step data) (fun total i => total+(data i).floating)
    NativeAnytime.State.total (fun _ _ => rfl) keys n offset h state

theorem run_steps {W : Nat} {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hM : 0 < M) (m D : Nat) (rule : Rule) (source : EntropyVector.Words W) :
    (run plan hM m D rule source).steps ≤ N := CounterFold.scan_steps _ _ _ _ _ _ _

theorem run_prefix {W : Nat} {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hM : 0 < M) (m D : Nat) (rule : Rule) (source : EntropyVector.Words W) :
    (run plan hM m D rule source).value.count = (run plan hM m D rule source).steps ∧
      (run plan hM m D rule source).steps ≤ N ∧
      (run plan hM m D rule source).value.mean =
        estimate (run plan hM m D rule source).steps
          ((run_steps plan hM m D rule source).trans plan.field_horizon)
          (Residue.expand hM profile.values) source := by
  let data : Fin BinaryGenerator.cardinal → Numeric.Budget.Value := Residue.expand hM profile.values
  have hprefix := CounterFold.scan_prefix (step data) (done profile m D rule)
    (counter source) N 0 (by simpa only [Nat.zero_add] using plan.field_horizon) initial
  have hs := CounterFold.scan_steps (step data) (done profile m D rule)
    (counter source) N 0 (by simpa only [Nat.zero_add] using plan.field_horizon) initial
  have hc : (run plan hM m D rule source).value.count = (run plan hM m D rule source).steps := by
    change NativeAnytime.State.count ((CounterFold.scan _ _ _ _ _ _ _).value) = _
    rw [hprefix,fold_count]
    simp only [initial,NativeAnytime.initial,Nat.zero_add,run,data]
  refine ⟨hc,hs,?_⟩
  unfold NativeAnytime.State.mean
  rw [hc]
  change NativeAnytime.State.total ((CounterFold.scan _ _ _ _ _ _ _).value) / _ = _
  rw [hprefix,fold_total]
  rfl

theorem numerical_error {W : Nat} {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hM : 0 < M) (n : Nat) (hn : 0 < n) (hnN : n ≤ N)
    (source : EntropyVector.Words W) :
    (estimate n (hnN.trans plan.field_horizon) (Residue.expand hM profile.values) source).isFinite = true ∧
      |(Numeric.IEEE.observed (estimate n (hnN.trans plan.field_horizon)
        (Residue.expand hM profile.values) source) : ℝ)-
          CounterFold.evaluate MeanOps.real n (hnN.trans plan.field_horizon)
            (fun i => ((Residue.expand hM (fun j => (input j).rational) i : ℚ) : ℝ)) (counter source)| ≤
        (NativeAnytime.numericalRadius profile n : ℝ) := by
  have h := Numeric.IEEE.counter_mean_roundoff (hnN.trans plan.field_horizon) (plan.numerical n hn hnN)
    (Residue.expand hM profile.values)
    (fun i => ((Residue.expand hM (fun j => (input j).rational) i : ℚ) : ℝ))
    (fun i => profile.represented_bound (Residue.row M hM i.val))
    (fun i => profile.related (Residue.row M hM i.val))
    (fun i => profile.conversion_bound (Residue.row M hM i.val)) (counter source)
  simpa only [estimate,Numeric.IEEE.observed_cast,Numeric.IEEE.MeanPlan.radius,Plan.numerical,
    NativeAnytime.numericalRadius] using h

theorem mean_eq (data : Fin BinaryGenerator.cardinal → ℝ) :
    BinaryMoments.wordProgram.expect data = populationMean data := by
  simp only [BinaryMoments.wordProgram,Program.expect_uniform,populationMean,smul_eq_mul,
    div_eq_mul_inv,mul_comm]

theorem population_bias (profile : Numeric.InputProfile input) (hM : 0 < M) :
    |BinaryMoments.wordProgram.expect
        (fun i : Fin BinaryGenerator.cardinal => ((Residue.expand hM (fun j => (input j).rational) i : ℚ) : ℝ))-
      (rationalPopulationMean (fun j => (input j).rational) : ℝ)| ≤ (biasAllowance profile : ℝ) := by
  have h := Statistics.residue_bias_le BinaryGenerator.cardinal M BinaryGenerator.cardinal_positive hM
    (fun j => (input j).rational) (NativeAnytime.statRange profile) (NativeAnytime.statRange_positive profile).le
    (NativeAnytime.statRange_bound profile)
  have h' : |(Residue.mean BinaryGenerator.cardinal M hM (fun j => (input j).rational) : ℝ)-
      (rationalPopulationMean (fun j => (input j).rational) : ℝ)| ≤ (biasAllowance profile : ℝ) := by
    unfold biasAllowance
    exact_mod_cast h
  rwa [Residue.mean_eq,rationalPopulationMean_cast,← mean_eq] at h'

theorem centered_sum {W n : Nat} (hnp : n ≤ BinaryGenerator.cardinal)
    (data : Fin BinaryGenerator.cardinal → ℝ) (source : EntropyVector.Words W) :
    EvenStitch.path data source n =
      (∑ i : Fin n, data (counter source (Fin.castLE hnp i)))-
        (n : ℝ)*BinaryMoments.wordProgram.expect data := by
  rw [EvenStitch.path,RademacherMenshov.blockSum]
  simp only [Nat.zero_add,Finset.sum_range]
  have he (i : Fin n) : EvenStitch.centeredObservation data i.val source =
      data (counter source (Fin.castLE hnp i))-BinaryMoments.wordProgram.expect data := by
    have hi : i.val < BinaryGenerator.cardinal := i.isLt.trans_le hnp
    simp only [EvenStitch.centeredObservation,dite_eq_left hi,counter_eq]
    rfl
  simp only [he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]

theorem centered_mean_error {W n : Nat} (hn : 0 < n) (hnp : n ≤ BinaryGenerator.cardinal)
    (data : Fin BinaryGenerator.cardinal → ℝ) (source : EntropyVector.Words W) :
    CounterFold.evaluate MeanOps.real n hnp data (counter source)-BinaryMoments.wordProgram.expect data =
      EvenStitch.path data source n/(n : ℝ) := by
  rw [CounterFold.evaluate_real,centered_sum hnp]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

private theorem wrong_prefix_inclusion {W : Nat} {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hM : 0 < M) (m D n : Nat) (hn : 0 < n) (hnN : n ≤ N)
    (source : EntropyVector.Words W)
    (hwrong : (radius profile m D n : ℝ) ≤
      |(Numeric.IEEE.observed (estimate n (hnN.trans plan.field_horizon)
          (Residue.expand hM profile.values) source) : ℝ)-
        (rationalPopulationMean (fun j => (input j).rational) : ℝ)|) :
    (EvenStitch.threshold (NativeAnytime.statRange profile) m D n.log2 : ℝ) ≤
      |EvenStitch.path
        (fun i : Fin BinaryGenerator.cardinal => ((Residue.expand hM (fun j => (input j).rational) i : ℚ) : ℝ))
        source n| := by
  let data : Fin BinaryGenerator.cardinal → ℝ :=
    fun i => ((Residue.expand hM (fun j => (input j).rational) i : ℚ) : ℝ)
  let output : ℝ := Numeric.IEEE.observed
    (estimate n (hnN.trans plan.field_horizon) (Residue.expand hM profile.values) source)
  let realMean := CounterFold.evaluate MeanOps.real n (hnN.trans plan.field_horizon) data (counter source)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have ht := abs_sub_le output realMean (rationalPopulationMean (fun j => (input j).rational) : ℝ)
  have hb := abs_sub_le realMean (BinaryMoments.wordProgram.expect data)
    (rationalPopulationMean (fun j => (input j).rational) : ℝ)
  have hnum := (numerical_error plan hM n hn hnN source).2
  have hpop := population_bias profile hM
  have hmean : (EvenStitch.radius (NativeAnytime.statRange profile) m D n : ℝ) ≤
      |realMean-BinaryMoments.wordProgram.expect data| := by
    simp only [radius,Rat.cast_add] at hwrong
    linarith
  rw [centered_mean_error hn] at hmean
  simp only [EvenStitch.radius,Rat.cast_div,Rat.cast_natCast,abs_div,abs_of_pos hnR] at hmean
  exact (div_le_div_iff_of_pos_right hnR).mp hmean

theorem simultaneous_native_bound {W : Nat} {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hM : 0 < M) (m : Nat) (hm : 2 ≤ m) (hmW : m ≤ W)
    (hbudget : W*2 ≤ BinaryGenerator.cardinal) (D : Nat) (hD : 0 < D) :
    (EntropyVector.seedProgram W).law.toMeasure.real
      {source | ∃ n : Nat, ∃ _hn : 0 < n, ∃ hnN : n ≤ N,
        (radius profile m D n : ℝ) ≤
          |(Numeric.IEEE.observed (estimate n (hnN.trans plan.field_horizon)
              (Residue.expand hM profile.values) source) : ℝ)-
            (rationalPopulationMean (fun j => (input j).rational) : ℝ)|} ≤
      (NativeAnytime.epochCount N : ℝ)/D := by
  let data : Fin BinaryGenerator.cardinal → ℝ :=
    fun i => ((Residue.expand hM (fun j => (input j).rational) i : ℚ) : ℝ)
  apply (measureReal_mono (μ := (EntropyVector.seedProgram W).law.toMeasure)
    (show _ ⊆ {source | ∃ n : Nat, 0 < n ∧ n ≤ BinaryGenerator.cardinal ∧
      n < 2^(NativeAnytime.epochCount N) ∧
        (EvenStitch.threshold (NativeAnytime.statRange profile) m D n.log2 : ℝ) ≤
          |EvenStitch.path data source n|} from ?_)).trans
    (EvenStitch.stitched_bound hm hmW hbudget data (NativeAnytime.statRange profile)
      (NativeAnytime.statRange_positive profile) (fun i => by
        dsimp only [data,Residue.expand]
        exact_mod_cast NativeAnytime.statRange_bound profile (Residue.row M hM i.val))
      (NativeAnytime.epochCount N) D hD)
  rintro source ⟨n,hn,hnN,hbad⟩
  exact ⟨n,hn,hnN.trans plan.field_horizon,hnN.trans_lt (NativeAnytime.before_epochCount N),
    wrong_prefix_inclusion plan hM m D n hn hnN source hbad⟩

theorem stopped_native_bound {W : Nat} {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hM : 0 < M) (m : Nat) (hm : 2 ≤ m) (hmW : m ≤ W)
    (hbudget : W*2 ≤ BinaryGenerator.cardinal) (D : Nat) (hD : 0 < D) (rule : Rule) :
    (EntropyVector.seedProgram W).law.toMeasure.real {source |
      0 < (run plan hM m D rule source).value.count ∧
      (radius profile m D (run plan hM m D rule source).value.count : ℝ) ≤
        |(Numeric.IEEE.observed (run plan hM m D rule source).value.mean : ℝ)-
          (rationalPopulationMean (fun j => (input j).rational) : ℝ)|} ≤
      (NativeAnytime.epochCount N : ℝ)/D := by
  apply (measureReal_mono (μ := (EntropyVector.seedProgram W).law.toMeasure)
    (show _ ⊆ {source | ∃ n : Nat, ∃ _hn : 0 < n, ∃ hnN : n ≤ N,
      (radius profile m D n : ℝ) ≤ |(Numeric.IEEE.observed
        (estimate n (hnN.trans plan.field_horizon) (Residue.expand hM profile.values) source) : ℝ)-
          (rationalPopulationMean (fun j => (input j).rational) : ℝ)|} from ?_)).trans
    (simultaneous_native_bound plan hM m hm hmW hbudget D hD)
  rintro source ⟨hn,hbad⟩
  have hp := run_prefix plan hM m D rule source
  refine ⟨_,hn,by rw [hp.1]; exact hp.2.1,?_⟩
  simpa only [hp.1,hp.2.2] using hbad

end Stochastic.NativeEven
