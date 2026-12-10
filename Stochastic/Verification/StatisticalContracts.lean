-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.CLI.Certify
public import Stochastic.CLI.Sketch

@[expose] public section

/-! Named report contracts preserve the complete statistical events while
allowing large concrete execution certificates to apply their generic
proofs without unfolding a finite seed law during elaboration. -/

namespace Stochastic.CLI.Certify

def ReportGuarantee (config : Config) (matrices : Matrices config.dimension) (truth : Bool) : Prop :=
  (EntropyVector.seedProgram (config.trials*config.dimension)).law.toOuterMeasure {source |
    certified config matrices truth source = true ∧
      (config.epsilon : ℝ) < BinomialTrials.probability (SeededTrials.referenceTrial config.dimension
        (fun words => failed truth (Freivalds.seededCheck matrices.A matrices.B matrices.C words)))} ≤
    ENNReal.ofReal (config.level : ℝ)

theorem report_guarantee (config : Config) (matrices : Matrices config.dimension) (truth : Bool)
    (hlevel : 0 < config.level) (hlevel1 : config.level < 1) : ReportGuarantee config matrices truth :=
  false_certification config matrices truth hlevel hlevel1

end Stochastic.CLI.Certify

namespace Stochastic.CLI.Sketch

open MeasureTheory

def ReportGuarantee (plan : AMS.Plan) (data : AMS.NonemptyStream) (bound : ℚ) : Prop :=
  (EntropyVector.seedProgram (plan.rows*2)).law.toMeasure {source |
    AMS.target data.values < ((AMS.interval (AMS.estimate plan.rows data.values source) plan.epsilon).lower : ℝ) ∨
      ((AMS.interval (AMS.estimate plan.rows data.values source) plan.epsilon).upper : ℝ) < AMS.target data.values} ≤
    ENNReal.ofReal (bound : ℝ)

theorem report_guarantee (plan : AMS.Plan) (data : AMS.NonemptyStream) (bound : ℚ)
    (hbound : bound = min (1 : ℚ) (2/((plan.rows : ℚ)*plan.epsilon^2))) :
    ReportGuarantee plan data bound := by
  let bad := {source | AMS.target data.values <
    ((AMS.interval (AMS.estimate plan.rows data.values source) plan.epsilon).lower : ℝ) ∨
    ((AMS.interval (AMS.estimate plan.rows data.values source) plan.epsilon).upper : ℝ) < AMS.target data.values}
  have h := plan.coverage data
  have h1 : (EntropyVector.seedProgram (plan.rows*2)).law.toMeasure bad ≤ 1 := by
    calc
      _ ≤ (EntropyVector.seedProgram (plan.rows*2)).law.toMeasure Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := by simp only [measure_univ]
  have hmin : (EntropyVector.seedProgram (plan.rows*2)).law.toMeasure bad ≤
      ENNReal.ofReal (min (1 : ℝ) (2/((plan.rows : ℝ)*(plan.epsilon : ℝ)^2))) := by
    rw [ENNReal.ofReal_min,ENNReal.ofReal_one]
    exact le_min h1 h
  have hp : ((min (1 : ℚ) (2/((plan.rows : ℚ)*plan.epsilon^2)) : ℚ) : ℝ) =
      min (1 : ℝ) (2/((plan.rows : ℝ)*(plan.epsilon : ℝ)^2)) := by
    push_cast
    rfl
  unfold ReportGuarantee
  rw [hbound,hp]
  exact hmin

end Stochastic.CLI.Sketch
