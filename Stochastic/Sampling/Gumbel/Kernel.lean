-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Gumbel.FloatCDF
public import Stochastic.Sampling.Gumbel.WordProduct
public import Stochastic.Statistics.Gumbel.Softmax
public import Stochastic.Sampling.Argmax.Cast
public import Stochastic.Sampling.Argmax.Iterative
public import Stochastic.Notation
@[expose] public section
namespace Stochastic.GumbelMidpoint
open Set MeasureTheory
open scoped BigOperators

/-- Scores are evaluated once into an array. The same smallest-index tie
rule is used for execution and in the mathematical output law. -/
def execute {n : Nat} (values : Fin (n+1) → Float) (words : EntropyVector.Words (n+1)) : Fin (n+1) :=
  let scores := Array.ofFn (fun i => Numeric.IEEE.observed (score (values i) (scalarCode (words i))))
  OrderedArgmax.chooseIterative (fun i : Fin (n+1) => scores[i.val]'
    (by simp only [scores,Array.size_ofFn]; exact i.isLt))

def kernel {n : Nat} (values : Fin (n+1) → Float) : Program (Fin (n+1)) := rand do
  let words ← EntropyVector.seedProgram (n+1)
  pure (execute values words)

theorem execute_real {n : Nat} (values : Fin (n+1) → Float) (words : EntropyVector.Words (n+1)) :
    execute values words=OrderedArgmax.choose (fun i => Numeric.IEEE.real (score (values i) (scalarCode (words i)))) := by
  unfold execute
  rw [OrderedArgmax.choose_iterative_eq]
  simp only [Array.getElem_ofFn]
  have cast := OrderedArgmax.choose_rat_cast
    (fun i => Numeric.IEEE.observed (score (values i) (scalarCode (words i))))
  simpa only [Numeric.IEEE.observed_cast] using cast.symm

theorem kernel_law {n : Nat} (values : Fin (n+1) → Float) :
    (kernel values).law.toMeasure=
      (Measure.pi (fun i => floatScoreLaw (values i))).map OrderedArgmax.choose := by
  have same : kernel values=(EntropyVector.seedProgram (n+1)).map (execute values) := rfl
  have function : execute values=
      (fun codes : Fin (n+1) → Code => OrderedArgmax.choose
        (fun i => Numeric.IEEE.real (score (values i) (codes i)))) ∘
          (fun words i => scalarCode (words i)) := funext (execute_real values)
  rw [same,Program.law_map,function,← PMF.map_comp,code_product]
  have composition : (fun codes : Fin (n+1) → Code => OrderedArgmax.choose
      (fun i => Numeric.IEEE.real (score (values i) (codes i))))=
        OrderedArgmax.choose ∘ (fun codes i => Numeric.IEEE.real (score (values i) (codes i))) := rfl
  rw [composition,← PMF.map_comp,FiniteProduct.map_coordinates (fun _ : Fin (n+1) => uniformLaw (2^32) (Nat.two_pow_pos 32))
      (fun i code => Numeric.IEEE.real (score (values i) code)) (fun _ => Measurable.of_discrete),
    ← PMF.toMeasure_map _ _ (OrderedArgmax.measurable_choose n),FiniteProduct.toMeasure]
  apply congrArg (fun measure : Measure (Fin (n+1) → ℝ) => measure.map OrderedArgmax.choose)
  apply congrArg (fun measures : Fin (n+1) → Measure ℝ => Measure.pi measures)
  funext i
  exact (PMF.toMeasure_map (fun code => Numeric.IEEE.real (score (values i) code))
    (uniformLaw (2^32) (Nat.two_pow_pos 32)) (Measurable.of_discrete)).symm

def errorBudget {n : Nat} (values : Fin (n+1) → Float) : ℚ :=
  min 1 (∑ i,cdfError (values i))

/-- Every event in the executed output label has this computed error
against ideal softmax. No pairwise-only independence or union over label
pairs is substituted for the complete score-vector law. -/
theorem output_event_bound {n : Nat} (values : Fin (n+1) → Float)
    (finite : ∀ i,(values i).isFinite=true) (bounded : ∀ i,|Numeric.IEEE.real (values i)|≤1024)
    (labels : Set (Fin (n+1))) :
    |(kernel values).law.toMeasure.real labels-
      ((Measure.pi (fun i => GumbelIdeal.score (Numeric.IEEE.real (values i)))).map OrderedArgmax.choose).real labels|≤
      (errorBudget values : ℝ) := by
  rw [kernel_law,errorBudget,Rat.cast_min,Rat.cast_one,Rat.cast_sum]
  apply le_min
  · have left := measureReal_le_one (μ := (kernel values).law.toMeasure) (s := labels)
    have right := measureReal_le_one (μ := (Measure.pi (fun i => GumbelIdeal.score (Numeric.IEEE.real (values i)))).map OrderedArgmax.choose) (s := labels)
    have left_nonnegative := measureReal_nonneg (μ := (kernel values).law.toMeasure) (s := labels)
    have right_nonnegative := measureReal_nonneg (μ := (Measure.pi (fun i => GumbelIdeal.score (Numeric.IEEE.real (values i)))).map OrderedArgmax.choose) (s := labels)
    rw [kernel_law] at left left_nonnegative
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · apply OrderedArgmax.output_event_bound
    · intro i
      unfold cdfError
      push_cast
      have h := scoreError_nonnegative (values i)
      positivity
    · exact fun i t => float_closed_cdf (values i) (finite i) (bounded i) t
    · exact fun i t => float_open_cdf (values i) (finite i) (bounded i) t

end Stochastic.GumbelMidpoint
