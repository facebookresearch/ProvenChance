-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Algorithms.Freivalds.Circuit.Compiler
public import Stochastic.Randomness.WordCircuit.SequenceOracle
public import Stochastic.Randomness.ChaCha20.BlockPRF
@[expose] public section

namespace Stochastic.Freivalds.Circuit
open WordCircuit
open scoped Matrix

theorem compile_queries {N : Nat} (A B C : MatrixN Seed64.prime N) :
    WordOracle.queries (compile A B C) = N := by
  simp only [compile, Sequence.compile_queries, bodyCode_queries, WordOracle.queries,
    Nat.add_zero]

theorem oracle_queries {N : Nat} (A B C : MatrixN Seed64.prime N)
    (horizon : N ≤ WordOracle.domain) :
    WordOracle.queries (WordOracle.compile horizon (compile A B C)) = N := by
  rw [WordOracle.compile, WordOracle.queries_reindex, compile_queries]

/-- Charges every operand read, full register copy and full eight-word block
reply. Repeated requests are charged again rather than treated as free. -/
theorem oracle_cost {N : Nat} (A B C : MatrixN Seed64.prime N)
    (horizon : N ≤ WordOracle.domain) :
    WordOracle.cost (WordOracle.compile horizon (compile A B C)) =
      60*N^3+343*N^2+466*N+52 := by
  have equation := WordOracle.compile_cost horizon (compile A B C)
  rw [compile_cost, compile_queries] at equation
  omega

theorem ideal_failure_bound {N : Nat} (A B C : MatrixN Seed64.prime N)
    (wrong : A * B ≠ C) :
    (((EntropyVector.seedProgram N).law.map
      (fun source => failure (seededCheck A B C source))) true).toReal ≤
        (Seed64.prime : ℝ)⁻¹ := by
  have bound : ((EntropyVector.seedProgram N).law.map
      (fun source => failure (seededCheck A B C source))) true ≤
        (Seed64.prime : ENNReal)⁻¹ := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    simpa only [failure, Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq] using
      seeded_false_accept_bound A B C wrong
  have realBound := ENNReal.toReal_mono (by norm_num [Seed64.prime]) bound
  simpa only [ENNReal.toReal_inv, ENNReal.toReal_natCast] using realBound

/-- A concrete computational guarantee for the actual seeded matrix checker.
The only source-security premise is the named bounded full-block ChaCha20 PRF
assumption. Failed field-seed admission remains an explicit unavailable result.
Matrix inequality is in the prime field; this does not assert an unconditional
integer-product guarantee or a physical uniform law for an OS entropy API. -/
theorem prf_failure_bound {N : Nat} (A B C : MatrixN Seed64.prime N)
    (wrong : A * B ≠ C) (fits : (N+7)/8 ≤ 2^32) (advantage : ℝ)
    (secure : ChaCha20.BlockPRF.Secure (60*N^3+343*N^2+466*N+52) N advantage) :
    (((ChaCha20.law N fits).map
      (fun source => failure (seededCheck A B C source))) true).toReal ≤
        (Seed64.prime : ℝ)⁻¹ + advantage := by
  have horizon : N ≤ WordOracle.domain := by
    change (N+7)/8 ≤ 4294967296 at fits
    change N ≤ 34359738368
    omega
  exact ChaCha20.WordPRF.algorithm_bound horizon fits (seededCheck A B C) failure
    (compile A B C) (funext (compile_run A B C)) (60*N^3+343*N^2+466*N+52) N advantage _
    (ChaCha20.BlockPRF.word_secure _ _ _ secure)
    (oracle_cost A B C horizon).le (oracle_queries A B C horizon).le
    (ideal_failure_bound A B C wrong)

end Stochastic.Freivalds.Circuit
