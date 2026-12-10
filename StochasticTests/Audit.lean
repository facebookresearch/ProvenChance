-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import StochasticTests.Laws
public import StochasticTests.Continuous
public import StochasticTests.Advanced
public import StochasticTests.Dependency
public import StochasticTests.Research
public import StochasticTests.Compilation
public import StochasticTests.Gaussian
public import StochasticTests.Numerical
public import StochasticTests.Frontier
public import StochasticTests.SeedLaws
public import StochasticTests.ReviewRepairs
public import Lean.Util.CollectAxioms

/-! Audit the complete exported project environment, including regression theorems. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let names : Array Name := env.constants.fold (init := #[]) fun names name _ =>
    let fromProject := match env.getModuleIdxFor? name with
      | some index =>
          let source := env.header.moduleNames[index.toNat]!
          (`Stochastic).isPrefixOf source || (`StochasticTests).isPrefixOf source
      | none => false
    if fromProject || (`Stochastic).isPrefixOf name || (`StochasticTests).isPrefixOf name then names.push name
    else names
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let required : Array Name := #[``Stochastic.rationalDeviationBound_correct,
    ``Stochastic.Probability.conditional_joint, ``Stochastic.DependentValue.independent,
    ``Stochastic.Tape.program_prefix_law, ``Stochastic.Trajectory.conditional_step,
    ``Stochastic.UnitUniform.index_law, ``Stochastic.Rejection.bounded_failure,
    ``Stochastic.Generator.reject_scan, ``Stochastic.certifiedMean_bound,
    ``Stochastic.SGD.gradient_unbiased, ``Stochastic.SGD.strong_convergence,
    ``Stochastic.SGD.certified_bound, ``Stochastic.SGD.untilToleranceAudited_timeout_bound,
    ``Stochastic.certifiedMean_execution_bound, ``Stochastic.SGD.certified_execution_bound,
    ``Stochastic.GaussianSeries.integral_remainder, ``Stochastic.GaussianBlocks.coupling_error,
    ``Stochastic.GaussianBlocks.certified_failure_mass, ``Stochastic.GaussianBlocks.float_failure_mass,
    ``Stochastic.Optimization.ConvexOracle.random_iterate_rate,
    ``Stochastic.Optimization.SmoothOracle.random_iterate_rate,
    ``Stochastic.Optimization.Nonconvex.objective_hasDerivAt,
    ``Stochastic.Optimization.L1.executable_risk, ``Stochastic.Optimization.Nonconvex.executable_stationarity,
    ``Stochastic.Concentration.adaptive_logarithmic_confidence, ``Stochastic.sampleMean_hoeffding,
    ``Stochastic.Numeric.Budget.chebyshev, ``Stochastic.Numeric.Budget.runLoop_error,
    ``Stochastic.PairwiseGenerator.rational_chebyshev, ``Stochastic.PairwiseGenerator.Budgeted.chebyshev,
    ``Stochastic.OptionalStopping.expectation_of_uniformIntegrable,
    ``Stochastic.RandomnessLimits.finite_program_gaussian, ``Stochastic.RandomnessLimits.finite_seed_prefix,
    ``Stochastic.Concentration.ville, ``Stochastic.Concentration.stitched_confidence,
    ``Stochastic.Concentration.stitchedMeanBoundary_sq_upper, ``Stochastic.Concentration.sampleMean_stitched,
    ``Stochastic.Optimization.ConvexKernel.weighted_regret_bounded,
    ``Stochastic.Optimization.ConvexKernel.randomized_risk,
    ``Stochastic.Optimization.SmoothKernel.randomized_stationarity,
    ``Stochastic.Optimization.SmoothKernel.ae_arbitrarily_late_stationary,
    ``Stochastic.Optimization.GaussianOptimization.ae_stationarity,
    ``Stochastic.Optimization.AbsoluteGaussian.randomized_risk,
    ``Stochastic.Optimization.GaussianExecution.nativeStep_related,
    ``Stochastic.Optimization.GaussianExecution.iterateLaw_trajectory,
    ``Stochastic.Sampler.iterationCertificate_program,
    ``Stochastic.SplitMix.mix_bijective, ``Stochastic.SplitMix.word_law,
    ``Stochastic.SplitMix.consecutive_not_independent,
    ``Stochastic.SplitMix.gaussian_failure_union, ``Stochastic.PairwiseGenerator.rational_median_bound,
    ``Stochastic.Verification.Term.encoded_injective, ``Stochastic.Verification.checkRow_decoded,
    ``Stochastic.Verification.kernelExprEq_sound, ``Stochastic.Verification.ExprKey.cache_hit_sound,
    ``Stochastic.Verification.checked_source_export, ``Stochastic.Verification.checkWitnessGraph_sound,
    ``Stochastic.Verification.Machine.compile_correct, ``Stochastic.Verification.Machine.sourceTrace_sound,
    ``Stochastic.Verification.finite_testing_not_universal,
    ``Stochastic.LawApproximation.conditional_transfer,
    ``Stochastic.SparseLaw.approximation_iff,
    ``Stochastic.SparseLaw.certificate_optimal,
    ``Stochastic.SeedLaw.evaluate_bound,
    ``Stochastic.Entropy.decode_encode,
    ``Stochastic.Entropy.uniform_seed_law,
    ``Stochastic.CLI.finiteFixed_source_bound,
    ``Stochastic.CLI.finiteStopped_source_timeout_bound,
    ``Stochastic.CLI.finiteFixed_selected_source_bound]
  for name in required do
    unless names.contains name do
      throwError "The axiom audit did not include required theorem {name}."
  for name in names do
    let axioms ← collectAxioms name
    for usedAxiom in axioms do
      unless allowed.contains usedAxiom do
        throwError "{name} depends on forbidden axiom {usedAxiom}"
  logInfo m!"Axiom audit passed for {names.size} project declarations; allowed: propext, Classical.choice, Quot.sound."
