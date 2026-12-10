-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.KeyExecution
public import Stochastic.Watermark.RepeatedKey
@[expose] public section

namespace Stochastic.WatermarkResearchCertificate

/-- The actual returned p-value is conservative and finite; empty/rejected
inputs remain outside the positive event. -/
theorem executed_detector (inputs : List WatermarkDetector.Context)
    (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    WatermarkDetector.keySource WatermarkDetector.Context
      {key | ∃ output, WatermarkDetector.evaluateExecuted inputs key = some output ∧
        Numeric.IEEE.real output ≤ alpha} ≤ ENNReal.ofReal alpha :=
  WatermarkDetector.evaluateExecuted_calibrated inputs alpha h0 h1

/-- Without deduplication, the executed 64-copy procedure violates calibration. -/
theorem repeated_context_counterexample :
    ¬ WatermarkPValue.wordMeasure
      {word | Numeric.IEEE.real (WatermarkRepeatedContext.rawRepeated word) ≤ (1/2^20 : ℝ)} ≤
        ENNReal.ofReal (1/2^20 : ℝ) := WatermarkRepeatedContext.repeated_context_not_calibrated

theorem repeated_random_key (context : WatermarkDetector.Context) :
    ¬ WatermarkDetector.keySource WatermarkDetector.Context
      {key | Numeric.IEEE.real (WatermarkRepeatedContext.rawKey context key) ≤ (1/2^20 : ℝ)} ≤
        ENNReal.ofReal (1/2^20 : ℝ) := WatermarkRepeatedContext.key_repeated_context_not_calibrated context

end Stochastic.WatermarkResearchCertificate
