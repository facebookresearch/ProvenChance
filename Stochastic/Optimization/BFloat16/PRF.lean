-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Optimization.BFloat16.Computational
public import Stochastic.Randomness.ChaCha20.BlockPRF
@[expose] public section

namespace Stochastic.BFloat16Quadratic

theorem Circuit.finish_queries {W : Nat} (m : Fin 33) : WordOracle.queries (finish (W := W) m) = 0 := by
  simp [finish, WordOracle.queries]

theorem Circuit.stepCode_queries {W : Nat} (i : Fin W) (next : WordCircuit.Code W 8) :
    WordOracle.queries (stepCode i next) = 1 + WordOracle.queries next := by
  simp [stepCode, WordOracle.queries]

theorem Circuit.loop_queries (m : Fin 33) (n : Nat) : WordOracle.queries (loop m n) = n := by
  induction n with
  | zero => exact finish_queries m
  | succ n ih => rw [loop, stepCode_queries, WordOracle.queries_reindex, ih]; omega

theorem Circuit.compile_queries (n : Nat) (initial : State) (m : Fin 33) :
    WordOracle.queries (compile n initial m) = n := by
  simp only [compile, WordOracle.queries, Nat.zero_add, loop_queries]

theorem Circuit.oracle_queries (n : Nat) (initial : State) (m : Fin 33)
    (horizon : n ≤ WordOracle.domain) :
    WordOracle.queries (WordOracle.compile horizon (compile n initial m)) = n := by
  rw [WordOracle.compile, WordOracle.queries_reindex, compile_queries]

/-- Exact reduction cost includes n full eight-word oracle replies, register
initialization, operand reads and full vector copies. The query count is n. -/
theorem Circuit.oracle_cost (n : Nat) (initial : State) (m : Fin 33)
    (horizon : n ≤ WordOracle.domain) :
    WordOracle.cost (WordOracle.compile horizon (compile n initial m)) = 126*n + 118 := by
  have equation := WordOracle.compile_cost horizon (compile n initial m)
  rw [compile_cost, compile_queries] at equation
  omega

/-- The executed bfloat16 optimizer has a statistical guarantee up to a
named full-block ChaCha20 PRF advantage. The complete failure computation and
its linear oracle work are proved, rather than supplied as extra premises. -/
theorem prf_failure_bound (n : Nat) (initial : State) (m : Fin 33) (positive : 0 < m.val)
    (fits : (n+7)/8 ≤ 2^32) (advantage : ℝ)
    (secure : ChaCha20.BlockPRF.Secure (126*n + 118) n advantage) :
    (((ChaCha20.law n fits).map (fun source => Circuit.failure m (wordRun n initial source))) true).toReal ≤
      ((1/4 : ℝ)^n * error initial^2 + (1-(1/4 : ℝ)^n)*(1025/49152)) / ((m.val : ℝ)/128)^2 + advantage := by
  have horizon : n ≤ WordOracle.domain := by
    change (n+7)/8 ≤ 4294967296 at fits
    change n ≤ 34359738368
    omega
  exact ChaCha20.WordPRF.algorithm_bound horizon fits (wordRun n initial) (Circuit.failure m)
    (Circuit.compile n initial m) (Circuit.compile_run n initial m) (126*n + 118) n advantage _
    (ChaCha20.BlockPRF.word_secure _ _ _ secure)
    (Circuit.oracle_cost n initial m horizon).le (Circuit.oracle_queries n initial m horizon).le
    (ideal_failure_bound n initial m positive)

end Stochastic.BFloat16Quadratic
