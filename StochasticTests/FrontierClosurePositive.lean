-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Research.FixedKeyCalibration
public import Stochastic.Randomness.AdaptivePRFTransfer
public import Stochastic.Watermark.MultipleDocuments.Source
public import Stochastic.Watermark.MultipleDocuments.ConditionalRate
@[expose] public section
namespace FrontierClosureTamperPositive
open Stochastic
open scoped ENNReal

def queryProgram : OracleProgram (Fin 1) (Fin 2) Nat :=
  .query 0 (fun reply => .pure reply.val)

theorem actual_label : queryProgram.run (fun _ => (0 : Fin 2))=0 := rfl

theorem actual_query_cost (oracle : Fin 1 → Fin 2) :
    (queryProgram.trace oracle).1.length=1 := rfl

theorem actual_bytes (words : EntropyVector.Words 2) : (EntropyVector.encode words).size=16 :=
  EntropyVector.encode_size words

theorem actual_probability :
    (uniformLaw 2 (by decide)).toOuterMeasure {key | FixedKeyCalibration.pvalue key≤1/2}=(2 : ENNReal)⁻¹ :=
  FixedKeyCalibration.exact_alarm_probability

end FrontierClosureTamperPositive
