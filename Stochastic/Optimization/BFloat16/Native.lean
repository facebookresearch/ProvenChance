-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Optimization.BFloat16.Quadratic
public import Stochastic.IID
public import FloatLib.Floats.Formats.BinaryInterchange.Dyadic.Decode
public import FloatLib.Floats.Formats.BinaryInterchange.Format.Catalog
@[expose] public section

namespace Stochastic.BFloat16Quadratic
open FloatLib.Floats.Formats.BinaryInterchange

/-- Decode the exact stored UInt16 with FloatLib's bfloat16 semantics. -/
def model (state : State) : Model FloatFormat.bfloat16 :=
  Model.ofNatBits (bits state).toNat

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/-- The format decoder returns the exact positive dyadic for each stored state. -/
theorem model_dyadic (state : State) : Model.toDyadic? (model state) =
    some { negative := false, significand := 128 + state.val, exponent := -7 } := by
  fin_cases state <;> decide +revert

/-- Every reachable stored pattern represents the rational used in the
SGD proof. This is an equality with the independent format decoder. -/
theorem model_decode (state : State) : Model.toRat? (model state) = some (value state) := by
  rw [Model.toRat?, model_dyadic]
  norm_num [FloatLib.Numerics.Dyadic.toRat, FloatLib.Numerics.Dyadic.signedSignificand, value]
  ring

/-- Native execution stores only the bfloat16 significand index and reads
each two-bit choice once. It never constructs a branching program tree. -/
def run : (n : Nat) → State → (Fin n → Fin 4) → State
  | 0, state, _ => state
  | n + 1, state, source => run n (step state (source 0)) (Fin.tail source)

def runBits (n : Nat) (initial : State) (source : Fin n → Fin 4) : UInt16 :=
  bits (run n initial source)

theorem run_eq_fold (n : Nat) (initial : State) (source : Fin n → Fin 4) :
    run n initial source = Program.foldValues step n initial source := by
  induction n generalizing initial with
  | zero => rfl
  | succ n ih => exact ih (step initial (source 0)) (Fin.tail source)

theorem program_eq_fold (n : Nat) (initial : State) :
    program n initial = Program.foldSamples n (Program.uniform 4 (by decide)) step initial := by
  induction n generalizing initial with
  | zero => rfl
  | succ n ih =>
    change Program.draw 4 _ (fun choice => program n (step initial choice)) =
      Program.draw 4 _ (fun choice =>
        Program.foldSamples n (Program.uniform 4 (by decide)) step (step initial choice))
    congr 1
    funext choice
    exact ih (step initial choice)

/-- The native iterate and the analyzed adaptive program are identical
under the full independent ticket law, including their order of consumption. -/
theorem run_program (n : Nat) (initial : State) :
    (Program.iid n (Program.uniform 4 (by decide))).map (run n initial) = program n initial := by
  rw [show run n initial = Program.foldValues step n initial from funext (run_eq_fold n initial),
    ← Program.foldSamples_eq_map_iid, ← program_eq_fold]

theorem run_law (n : Nat) (initial : State) :
    (Program.iid n (Program.uniform 4 (by decide))).law.map (run n initial) =
      (program n initial).law := by
  rw [← Program.law_map, run_program]

/-- The theorem describes the actual UInt16 returned by native execution. -/
theorem runBits_decode (n : Nat) (initial : State) (source : Fin n → Fin 4) :
    Model.toRat? (Model.ofNatBits (fmt := FloatFormat.bfloat16)
      (runBits n initial source).toNat) = some (value (run n initial source)) :=
  model_decode (run n initial source)

theorem run_mse_bound (n : Nat) (initial : State) :
    (Program.iid n (Program.uniform 4 (by decide))).expect
      (fun source => error (run n initial source)^2) ≤
        (1 / 4 : ℝ)^n * error initial^2 +
          (1 - (1 / 4 : ℝ)^n) * (1025 / 49152) := by
  have result := mse_bound n initial
  rw [← run_program, Program.expect_map] at result
  exact result

end Stochastic.BFloat16Quadratic
