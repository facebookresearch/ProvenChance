-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

import Stochastic
import StochasticTests.Research
import StochasticTests.ResearchUpdates
import StochasticTests.ResearchFrontier
import StochasticTests.FreivaldsCircuit
import StochasticTests.FreshPrecision
import StochasticTests.WalshThree
import StochasticTests.Compilation
import StochasticTests.SeedLaws
import StochasticTests.BinaryResearch
import StochasticTests.Certification
import StochasticTests.Sketch
import StochasticTests.Hutchinson
import StochasticTests.IEEEGrid53Word
import StochasticTests.CountMin
import StochasticTests.CountSketch
import StochasticTests.PolynomialMedian
import StochasticTests.GaussianNative
import StochasticTests.GaussianSource
import StochasticTests.ExponentialLaplaceNative
import StochasticTests.ParameterizedSamplers
import StochasticTests.ContinuousCompilerNative
import StochasticTests.MomentInvariant
import StochasticTests.CategoricalBlock
import StochasticTests.Watermark
import StochasticTests.WatermarkPolynomial
import StochasticTests.WatermarkTokens
import StochasticTests.CFTP
import StochasticTests.CFTPSources
import StochasticTests.CFTPUnbounded
import StochasticTests.PathCoupling
import StochasticTests.PathCouplingStationary
import StochasticTests.UnbiasedMCMC
import StochasticTests.WatermarkWindow
import StochasticTests.SpeculativeDual
import StochasticTests.GaussianSmoothing
import StochasticTests.GaussianChosen
import StochasticTests.Gumbel
import StochasticTests.PixelSmoothing
import StochasticTests.SpeculativeGumbel
import StochasticTests.SpeculativeHybrid
import StochasticTests.SpeculativeBuffers
import StochasticTests.SpeculativeFailures
import StochasticTests.Speculative
import StochasticTests.WatermarkRefined
import StochasticTests.WatermarkRefinedTokens
import Stochastic.Sampling.IEEEPrefixProgram
import Stochastic.Sampling.FloatBernoulli
import Stochastic.CLI.Sketch
import Stochastic.Randomness.AdaptiveRounding
import Stochastic.Randomness.OracleBoundary
import Mathlib.Tactic.NormNum.Prime

open Stochastic

private def ensure (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def getOk {ε α : Type} [Repr ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError s!"unexpected error: {reprStr error}")

private def ensureError {ε α : Type} (result : Except ε α) (message : String) : IO Unit :=
  match result with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError message)

private def getSome {α : Type} (result : Option α) (message : String) : IO α :=
  match result with
  | some value => pure value
  | none => throw (IO.userError message)

private def splitMixVectors : IO Unit := do
  -- Independently calculated reference vectors, including unsigned wraparound.
  let vectors : Array (Nat × Array Nat × Array Nat) := #[
    (0, #[16294208416658607535, 7960286522194355700, 487617019471545679],
      #[11400714819323198485, 4354685564936845354, 15755400384260043839]),
    (1, #[10451216379200822465, 13757245211066428519, 17911839290282890590],
      #[11400714819323198486, 4354685564936845355, 15755400384260043840]),
    (42, #[13679457532755275413, 2949826092126892291, 5139283748462763858],
      #[11400714819323198527, 4354685564936845396, 15755400384260043881]),
    (18446744073709551615, #[16490336266968443936, 16834447057089888969, 4048727598324417001],
      #[11400714819323198484, 4354685564936845353, 15755400384260043838])]
  for (seed, words, states) in vectors do
    let mut generator : Generator := ⟨seed.toUInt64⟩
    for i in [:words.size] do
      let (word, next) := generator.next
      ensure (word.toNat == words[i]!) s!"SplitMix64 word mismatch: seed {seed}, step {i}"
      ensure (next.state.toNat == states[i]!) s!"SplitMix64 state mismatch: seed {seed}, step {i}"
      generator := next

private def samplingBoundaries : IO Unit := do
  let generator : Generator := ⟨0⟩
  let (singleton, same) ← getOk (generator.sampleFin 1 (by decide) 0)
  ensure (singleton.val == 0 && same == generator) "singleton draw consumed state or required fuel"
  match generator.sampleFin 2 (by decide) 0 with
  | .error (.exhausted 2) => pure ()
  | _ => throw (IO.userError "zero rejection budget did not fail explicitly")
  let large := 9223372036854775809
  match generator.sampleFin large (by decide) 1 with
  | .error (.exhausted n) => ensure (n == large) "incorrect exhausted range"
  | _ => throw (IO.userError "first out-of-prefix word should have been rejected")
  let (accepted, next) ← getOk (generator.sampleFin large (by decide) 2)
  ensure (accepted.val == 7960286522194355700) "rejection loop did not accept the second reference word"
  ensure (next.state.toNat == 4354685564936845354) "rejection loop did not consume both words"
  let (full, fullNext) ← getOk (generator.sampleFin 18446744073709551616 (by decide) 1)
  ensure (full.val == 16294208416658607535 && fullNext.state.toNat == 11400714819323198485)
    "full 64-bit sampling range is incorrect"
  match generator.sampleFin 18446744073709551617 (by decide) with
  | .error (.unsupportedBound 18446744073709551617) => pure ()
  | _ => throw (IO.userError "oversized range was silently truncated")

private def sequencing : IO Unit := do
  let generator : Generator := ⟨0⟩
  let draw := Program.uniform 3 (by decide)
  let ((first, second), afterTwo) ← getOk ((draw.pair draw).run generator)
  ensure (first.val == 1 && second.val == 0) "paired draws reseeded or reordered the generator"
  ensure (afterTwo.state.toNat == 4354685564936845354) "paired draw state is incorrect"
  let (third, afterThree) ← getOk (draw.run afterTwo)
  ensure (third.val == 1 && afterThree.state.toNat == 15755400384260043839)
    "resuming the returned generator state changed the stream"
  let replay ← getOk ((draw.pair draw).run generator)
  ensure (replay == ((first, second), afterTwo)) "seeded execution is not reproducible"
  let (value, unchanged) ← getOk ((Program.pure (42 : Nat)).run generator 0)
  ensure (value == 42 && unchanged == generator) "pure execution sampled or required fuel"
  ensureError ((draw.pair draw).run generator 0) "sampling failure was swallowed by sequencing"

private def streaming : IO Unit := do
  let data : Dataset Float := ⟨#[1.0, 1.0], by decide⟩
  let n := 1000000
  let (value, finalState) ← getOk ((data.estimate MeanOps.floating n (by decide)).run ⟨42⟩)
  ensure (value == 1.0) "large streaming estimator changed a constant observation"
  let expectedState := (42 + n * 11400714819323198485) % 18446744073709551616
  ensure (finalState.state.toNat == expectedState) "large streaming estimator skipped or repeated a draw"

private def decimalInput : IO Unit := do
  for (text, expected) in ([
      ("1.25", (5 / 4 : ℚ)), ("-7.5e-1", (-3 / 4 : ℚ)), ("2e3", (2000 : ℚ)),
      ("0.1", (1 / 10 : ℚ)), ("-0", (0 : ℚ))] : List (String × ℚ)) do
    let value ← getOk (Input.parseNumber text)
    ensure (value.rational == expected && value.floating.isFinite) s!"incorrect decimal parse: {text}"
  let wide ← getOk (Input.parseNumber "1e400")
  ensure (wide.rational == (10 ^ 400 : ℚ) && !wide.floating.isFinite)
    "wide exact decimal lost its rational value or incorrectly claimed finite Float input"
  for text in ["NaN", "Infinity", "true", "null", "\"1.25\"", "[1]", "1e1001", "1e-1001",
      "1e999999999", "1e-999999999", "1E+999999999", " 1e999999999 ",
      "1e999999999junk", "1e999999999e1", "[1e999999999]", "01", "1."] do
    ensureError (Input.parseNumber text) s!"invalid or unsupported number was accepted: {text}"
  let data ← getOk (Input.parseData " # comment\r\n\n1.25\r\n -0.75 \n2e0\n")
  ensure (data.values.size == 3) "blank lines or comments affected dataset size"
  ensure ((Input.rationalData data).values == #[(5 / 4 : ℚ), -3 / 4, 2])
    "dataset decimal conversion lost exact values"
  ensureError (Input.parseData "\n # empty\n") "empty dataset was accepted"
  match Input.parseData "1\n# comment\ninvalid\n" with
  | .error reason => ensure (reason.startsWith "line 3:") "dataset error omitted the source line"
  | .ok _ => throw (IO.userError "invalid dataset row was accepted")

private def options : IO Unit := do
  let config ← getOk (CLI.parseArgs ["mean", "data.txt", "--samples", "20", "--seed",
    "18446744073709551615", "--backend", "rational", "--epsilon", "0.25"])
  ensure (config.samples == 20 && config.seed.toNat == 18446744073709551615 &&
    config.backend == .rational) "valid CLI options were interpreted incorrectly"
  match config.epsilon with
  | some epsilon => ensure (epsilon.value == (1 / 4 : ℚ)) "CLI threshold was rounded"
  | none => throw (IO.userError "CLI omitted the deviation threshold")
  for args in [
      ["--samples", "0"], ["--samples", "1000001"], ["--samples", "-1"],
      ["--seed", "18446744073709551616"], ["--seed", "-1"],
      ["--backend", "unknown"], ["--epsilon", "0"], ["--epsilon", "-1"],
      ["--samples"], ["--seed"], ["--backend"], ["--epsilon"], ["--unknown"]] do
    ensureError (CLI.parseArgs (["mean", "data.txt"] ++ args)) s!"invalid CLI options accepted: {args}"

private def inputLimits : IO Unit := do
  let limits : Input.Limits := {maxBytes := 4, maxRows := 2, maxLineBytes := 1}
  let boundary ← getOk (Input.parseData "1\n2\n" limits)
  ensure (boundary.values.size == 2) "an input exactly at its limits was rejected"
  ensureError (Input.parseData "1\n2\n" {limits with maxBytes := 3}) "byte limit was ignored"
  match Input.parseData "1\n2\n" {limits with maxRows := 1} with
  | .error reason => ensure (reason.startsWith "line 2:") "row-limit error lost its line number"
  | .ok _ => throw (IO.userError "observation limit was ignored")
  ensureError (Input.parseData "10\n" limits) "raw line-byte limit was ignored"
  ensureError (Input.parseData "#é\n1\n" {maxBytes := 5}) "UTF-8 bytes were counted as characters"
  ensureError (Input.parseData "#é\n1\n" {maxLineBytes := 2}) "comment line-byte limit was ignored"
  ensureError (Input.parseData "1" {maxBytes := 0}) "zero byte limit accepted data"
  ensureError (Input.parseData "1" {maxRows := 0}) "zero row limit accepted data"
  ensureError (Input.parseData "\n\n1" {maxLines := 2}) "raw-line limit was ignored"
  let oneLine ← getOk (Input.parseData "1\n" {maxLines := 1})
  ensure (oneLine.values.size == 1) "a trailing newline was counted as an additional raw line"
  let config : CLI.Config := {path := "unused", samples := 1000001, positive := by decide}
  ensureError (CLI.validate config) "direct CLI configuration bypassed the sample limit"
  for label in ["--samples", "--seed"] do
    ensureError (CLI.parseNatural (String.ofList (List.replicate 4096 '9')) label)
      "unbounded integer option was parsed"

private def populationStatistics : IO Unit := do
  -- A realistic large dataset catches accidental repeated full-dataset means
  -- in the variance computation; the native suite has a fixed overall timeout.
  let data : Dataset ℚ := ⟨Array.replicate 20000 (7/4 : ℚ), by simp⟩
  ensure (rationalPopulationMean data.get == (7/4 : ℚ)) "large dataset mean changed"
  ensure (rationalPopulationVariance data.get == 0) "constant population variance is nonzero"

private def arithmeticBackends : IO Unit := do
  let data ← getOk (Input.parseData "1\n3\n")
  let rationalConfig : CLI.Config :=
    { path := "unused"
      samples := 2
      positive := by decide
      seed := 0
      backend := .rational
      rng := .splitmix }
  let floatingConfig := {rationalConfig with backend := .floating}
  ensure ((← getOk (CLI.evaluate rationalConfig data)) == "2") "incorrect exact rational mean"
  ensure ((← getOk (CLI.evaluate floatingConfig data)) == "2") "incorrect floating mean"
  let huge ← getOk (Input.parseData "1e308\n")
  let fallback ← getOk (CLI.evaluateReport floatingConfig huge)
  ensure (fallback.numericalFallback && fallback.result.reference == (10 ^ 308 : ℚ) &&
    fallback.result.represented == fallback.result.reference && fallback.result.radius == 0)
    "non-finite arithmetic did not return its total exact shadow"
  let exactHuge ← getOk (CLI.evaluate rationalConfig huge)
  ensure (exactHuge != "0") "rational backend overflowed on finite decimal input"

private def totalFiniteExecution : IO Unit := do
  for seed in ([0, 42, 18446744073709551615] : List UInt64) do
    let (word, _) := Generator.next ⟨seed⟩
    let digits := Seed64.digitsEquiv seed
    ensure (digits.1.val == word.toNat / 4294967296 && digits.2.val == word.toNat % 4294967296)
      "prime-field seed digits did not come from the actual first mixed word"
  let data ← getOk (Input.parseData "1\n3\n")
  let qdata : Fin data.values.size → ℚ := fun i => (data.get i).rational
  let center := rationalPopulationMean qdata
  let bias := FiniteMean.bias data.values.size data.nonempty qdata
  ensure (bias == 1 / (Seed64.prime : ℚ)) "residue imbalance was omitted from the actual-seed bias"
  ensure (Residue.variance Seed64.prime data.values.size data.nonempty qdata ==
    1 - 1 / (Seed64.prime : ℚ)^2) "weighted prime-field variance is incorrect"
  let unsupported : UInt64 := 3558559446808474027
  ensure ((Generator.next ⟨unsupported⟩).1.toNat == 18446744073709551615 &&
    (Seed64.extract unsupported).isNone) "unsupported seed fixture no longer reaches the total fallback"
  let config : CLI.Config := {path := "unused", samples := 2, seed := unsupported}
  let fallback ← getOk (CLI.evaluateReport config data)
  ensure (fallback.seedFallback && !fallback.numericalFallback && !fallback.samplingFallback &&
    fallback.result.represented == center && fallback.result.radius == 0)
    "seed fallback did not return the exact empirical mean with zero numerical radius"
  let stopped := FiniteSGD.evaluateUntil 20 (by decide) data.values.size data.nonempty data.get
    ⟨0, 0.0⟩ (1/2) 0
  let reference := FiniteSGD.referenceUntil 20 (by decide) data.values.size data.nonempty qdata 0 (1/2) 0
  ensure (stopped.steps == reference.steps && stopped.halted == reference.halted &&
    stopped.result.reference == reference.value.2 && stopped.steps ≤ 20)
    "audited stopping changed the reference or consumption count"
  if stopped.halted then
    ensure (stopped.result.targetError center < (1/2 : ℚ) + stopped.result.radius)
      "total stopping result violated its returned-value guarantee"
  let wide ← getOk (Input.parseData "1e309\n")
  let overflow ← getOk (CLI.evaluateReport {config with seed := 42} wide)
  ensure (overflow.numericalFallback && !overflow.seedFallback &&
    overflow.result.represented == (10^309 : ℚ) && overflow.result.radius == 0)
    "valid wide decimal did not produce a total exact result"
  let constant : Input.Number := ⟨7/4, 1.75⟩
  let sustained := FiniteMean.evaluate 100000 (by decide) 1 (by decide) (fun _ => constant) 42
  ensure (sustained.reference == (7/4 : ℚ) && sustained.represented == (7/4 : ℚ) && sustained.radius == 0)
    "sustained finite-seed audited execution changed a constant observation"
  ensure (Residue.mean Seed64.prime 20000 (by decide) (fun _ => (7/4 : ℚ)) == (7/4 : ℚ) &&
    Residue.variance Seed64.prime 20000 (by decide) (fun _ => (7/4 : ℚ)) == 0)
    "large weighted statistics changed a constant population or repeated its mean per row"

private def floatingDisplay : IO Unit := do
  let precise ← getOk (Input.parseNumber "1.2345678901234567")
  ensure (formatFloat precise.floating == "1.2345678901234567") "floating display lost significant digits"
  let tiny ← getOk (Input.parseNumber "1e-300")
  ensure (formatFloat tiny.floating == "1e-300") "floating display rounded a tiny value to zero"
  let negativeZero ← getOk (Input.parseNumber "-0")
  ensure (negativeZero.floating.toBits.toNat == 9223372036854775808) "input lost negative zero"
  ensure (formatFloat negativeZero.floating == "-0") "floating display lost the sign of zero"
  ensure (scientificDecimal 123456789012345665 0 false == "1.2345678901234566e17")
    "decimal tie was not rounded to an even digit"
  ensure (scientificDecimal 123456789012345675 0 false == "1.2345678901234568e17")
    "decimal tie was not rounded upward to an even digit"
  let checkWord (word : UInt64) : IO Unit := do
    let value := Float.ofBits word
    if value.isFinite then
      let parsed ← getOk (Input.parseNumber (formatFloat value))
      ensure (parsed.floating.toBits == word) s!"decimal report did not round-trip IEEE word {word.toNat}"
  for word in ([0, 0x8000000000000000, 1, 0x000fffffffffffff, 0x0010000000000000,
      0x3fb999999999999a, 0x3ff0000000000000, 0x7fefffffffffffff, 0xffefffffffffffff] : List UInt64) do
    checkWord word
  let mut generator : Generator := ⟨42⟩
  for _ in [:1000] do
    let (word, next) := generator.next
    checkWord word
    generator := next

private def numericalCertificates : IO Unit := do
  let decimal ← getOk (Input.parseNumber "0.1")
  let c ← getSome (Numeric.certify decimal) "finite decimal did not receive an IEEE certificate"
  ensure (c.reference == (1/10 : ℚ) && c.represented == (3602879701896397/36028797018963968 : ℚ))
    "IEEE decoder did not recover the exact binary value of 0.1"
  ensure (c.radius == (1/180143985094819840 : ℚ)) "decimal-conversion error was not included"
  for word in ([0, 0x8000000000000000] : List UInt64) do
    ensure (Numeric.rationalValue (Float.ofBits word) == some (0 : ℚ)) "signed zero decoding changed its value"
  ensure (Numeric.rationalValue (Float.ofBits 1) == some ((1 : ℚ) / 2^1074))
    "minimum subnormal was not decoded exactly"
  ensure (Numeric.rationalValue (Float.ofBits 0x7fefffffffffffff) ==
    some (((2^53-1 : Nat) : ℚ) * 2^971)) "maximum finite IEEE value was not decoded exactly"
  for word in ([0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000000] : List UInt64) do
    ensure (Numeric.rationalValue (Float.ofBits word) == none) "non-finite IEEE value received a rational meaning"
  let big ← getOk (Input.parseNumber "1e16")
  let one ← getOk (Input.parseNumber "1")
  let negative ← getOk (Input.parseNumber "-1e16")
  let cancelled := MeanOps.audited.add (MeanOps.audited.add big one) negative
  let cancellation ← getSome (Numeric.certify cancelled) "finite cancellation was not certified"
  ensure (cancellation.reference == 1 && cancellation.represented == 0 && cancellation.radius == 1)
    "certificate omitted accumulated arithmetic error"
  let huge ← getOk (Input.parseNumber "1e308")
  match Numeric.certify (MeanOps.audited.add huge huge) with
  | none => pure ()
  | some _ => throw (IO.userError "overflowed arithmetic received a certificate")

private def gradientExecution : IO Unit := do
  let observations ← getOk (Input.parseData "1\n3\n")
  let exact := Input.rationalData observations
  let floating := Input.floatingData observations
  let seed : Generator := ⟨0⟩
  let initial ← getOk (Input.parseNumber "100")
  let (reference, state) ← getOk ((SGD.estimate GradientOps.rational 2 exact.values.size
    exact.nonempty exact.get initial.rational).run seed)
  let (plain, floatingState) ← getOk ((SGD.estimate GradientOps.floating 2 floating.values.size
    floating.nonempty floating.get initial.floating).run seed)
  let (audited, auditedState) ← getOk ((SGD.estimate GradientOps.audited 2 observations.values.size
    observations.nonempty observations.get initial).run seed)
  ensure (reference == 2 && audited.rational == reference &&
    audited.floating.toBits == plain.toBits && state == floatingState && state == auditedState)
    "SGD backends changed arithmetic order or sampling choices"
  let (empty, unchanged) ← getOk ((SGD.estimate GradientOps.rational 0 exact.values.size
    exact.nonempty exact.get initial.rational).run seed 0)
  ensure (empty == 100 && unchanged == seed) "zero-update SGD did not preserve its initial state"
  let singleton ← getOk (Input.parseData "1\n")
  let largeInitial ← getOk (Input.parseNumber "1e16")
  let (result, _) ← getOk ((SGD.certified 1 singleton.values.size singleton.nonempty singleton.get
    largeInitial).run seed)
  let c ← getSome result "finite SGD result was not certified"
  ensure (c.reference == 1 && c.represented == 0 && c.radius == 1)
    "SGD certificate assumed exact subtraction for Float"

private def stoppedExecution : IO Unit := do
  let step (state : Nat) (i : Fin 2) := state + i.val + 1
  let sample := Program.uniform 2 (by decide)
  let seed : Generator := ⟨0⟩
  let (already, unchanged) ← getOk ((Program.loopUntil 10 sample step (fun _ => true) 0).run seed 0)
  ensure (already.halted && already.steps == 0 && unchanged == seed)
    "already-stopped loop consumed a sample"
  let (timeout, timeoutState) ← getOk ((Program.loopUntil 0 sample step (fun _ => false) 0).run seed 0)
  ensure (!timeout.halted && timeout.steps == 0 && timeoutState == seed)
    "zero-horizon timeout was confused with success"
  let (stopped, afterOne) ← getOk ((Program.loopUntil 100 sample step (fun n => n > 0) 0).run seed)
  ensure (stopped.halted && stopped.steps == 1 && stopped.value == 2 && afterOne == seed.next.2)
    "early stopping consumed unused future words"
  let (exhausted, afterThree) ← getOk ((Program.loopUntil 3 sample step (fun _ => false) 0).run seed)
  ensure (!exhausted.halted && exhausted.steps == 3 && afterThree.state.toNat == 15755400384260043839)
    "bounded timeout did not consume precisely its horizon"
  ensureError ((Program.loopUntil 1 sample step (fun _ => false) 0).run seed 0)
    "stopping loop swallowed a sampler failure"
  let observations ← getOk (Input.parseData "1\n3\n")
  let exact := Input.rationalData observations
  let initial ← getOk (Input.parseNumber "0")
  let (r, rstate) ← getOk ((SGD.untilTolerance 20 exact.values.size exact.nonempty exact.get 0 (1/2)).run seed)
  let (a, astate) ← getOk ((SGD.untilToleranceAudited 20 observations.values.size observations.nonempty
    observations.get initial (1/2)).run seed)
  ensure (r.halted && r.steps == 2 && r.value.2 == 2 && a.halted == r.halted &&
    a.steps == r.steps && a.value.2.rational == r.value.2 && astate == rstate)
    "certified early stopping diverged from its exact reference protocol"

private def executionTrace : IO Unit := do
  let program : Program (Fin 3 × Nat) := do
    let i ← sample[3]
    let j ← sample[i.val+1]
    return (i, j.val)
  let seed : Generator := ⟨0⟩
  let (plain, plainState) ← getOk (program.run seed)
  let ((value, trace), traceState) ← getOk ((program.traced 10).run seed)
  ensure (plain == value && plainState == traceState && trace.length == 2)
    "tracing changed the value, generator state, or number of draws"
  let entries := trace.toArray
  for (entry, i) in trace.zipIdx do
    ensure (entry.site == 10+i && entry.index.val < entry.bound)
      "trace has an incorrect site or out-of-range index"
  let first ← getSome entries[0]? "trace omitted the first draw"
  let second ← getSome entries[1]? "trace omitted the second draw"
  ensure (first.bound == 3 && second.bound == plain.1.val+1)
    "trace lost an outcome-dependent sampling bound"
  ensureError ((program.traced 0).run seed 0) "trace swallowed a sampling error"

private def wordTapeProtocol : IO Unit := do
  let seed : Generator := ⟨0⟩
  for bound in [2, 3, 9223372036854775809, 18446744073709551616] do
    if hb : 0 < bound then
      for fuel in [0, 1, 2, 8] do
        let native := (seed.reject fuel bound hb ((UInt64.size/bound)*bound)).toOption.map Prod.fst
        let scanned := Rejection.scan fuel UInt64.size bound hb (fun i => (seed.wordAt i).toFin)
        ensure (native == scanned) s!"native rejection differs from its word tape: {bound}, {fuel}"
  for word in [:8] do
    if hw : word < 8 then
      let decoded := Rejection.decode 8 3 (by decide) ⟨word, hw⟩
      if word < 6 then
        ensure (decoded.map Fin.val == some (word%3)) "small-word rejection changed a successful residue"
      else ensure (decoded == none) "out-of-prefix word was accepted"

private def gaussianExecution : IO Unit := do
  let points := GaussianSampler.defaultPoints
  ensure (points.size == 386) "Gaussian enclosure grid changed without updating its fixture"
  ensure (GaussianSampler.failureCount 64 points (1/4) == 2)
    "Gaussian sampler did not preserve its two explicit tail failures"
  ensure (GaussianSampler.failureCount 64 points (1/8) == 6)
    "a tighter Gaussian error budget did not preserve enclosure failures"
  ensure (GaussianSampler.failureCount 64 points 0 == 64)
    "a zero-radius finite Gaussian approximation claimed an exact continuous sample"
  let mean ← getOk (Input.parseNumber "2")
  let scale ← getOk (Input.parseNumber "3")
  for site in [:64] do
    if hs : site < 64 then
      let q := GaussianSampler.output points (1/4) (⟨site, hs⟩ : Fin 64)
      match q with
      | none =>
        ensure ((GaussianFloat.certify mean scale q).isNone)
          "Gaussian affine conversion swallowed a tail failure"
      | some value =>
        ensure (Numeric.rationalValue (GaussianFloat.rationalToFloat value) == some value)
          "Gaussian dyadic conversion changed the represented value"
        let c ← getSome (GaussianFloat.certify mean scale q) "finite Gaussian affine output failed"
        ensure (c.reference == 2+3*value && c.radius == 0)
          "Gaussian affine certificate has an incorrect reference or arithmetic radius"
  ensure (GaussianFloat.failureCount mean scale 64 points (1/4) == 2)
    "finite affine conversion introduced an unexpected failure"
  let seed : Generator := ⟨0⟩
  let (draw, state) ← getOk (GaussianSampler.standard.run seed)
  ensure (draw == some (83/128 : ℚ) && state == seed.next.2)
    "native Gaussian sampler changed its quantization or random-word consumption"
  let (affine, affineState) ← getOk
    ((GaussianFloat.sampler mean scale 64 (by decide) points (1/4)).program.run seed)
  let c ← getSome affine "native certified Gaussian sampler failed on its successful fixture"
  ensure (c.reference == (505/128 : ℚ) && c.radius == 0 && affineState == state)
    "certified Gaussian execution diverged from its rational sampler"
  let zeroScale ← getOk (Input.parseNumber "-0")
  let (deterministic, unchanged) ← getOk
    ((GaussianFloat.sampler mean zeroScale 64 (by decide) points (1/4)).program.run seed 0)
  let z ← getSome deterministic "zero-scale Gaussian did not return its finite mean"
  ensure (z.reference == 2 && z.represented == 2 && z.radius == 0 && unchanged == seed &&
    GaussianFloat.failureCount mean zeroScale 64 points (1/4) == 0)
    "zero-scale Gaussian required randomness or retained a tail failure"

private def compiledExecution : IO Unit := do
  let seed : Generator := ⟨0⟩
  let (value, state) ← getOk (StochasticTests.Research.sumSampler.program.run seed)
  ensure (value == (11/8 : ℚ) && state == seed.next.2.next.2)
    "compiled continuous sampler changed its executable value or state threading"
  ensureError (StochasticTests.Research.sumSampler.program.run seed 0)
    "compiled sampler swallowed a random-source failure"
  let (adaptive, adaptiveState) ← getOk (StochasticTests.Compilation.adaptive.program.run seed)
  ensure (adaptive == value && adaptiveState == state)
    "adaptive conditional compilation changed its native shift or state threading"
  let (fixed, fixedState) ← getOk (StochasticTests.Compilation.fixed.program.run seed)
  ensure (fixed == value && fixedState == state)
    "transporting a sampler to its prob-do model changed native execution"

private def sparseGaussianExecution : IO Unit := do
  let config := GaussianBlocks.standardConfig
  let table := config.build
  let failures := GaussianBlocks.failureCount table
  ensure (table.entries.length == 1024 && failures == 24410)
    "full-word Gaussian table lost its sparse size or useful explicit failure bound"
  IO.println s!"Gaussian full-word profile: {table.entries.length} brackets, {failures}/{config.cells} failures"
  let profile ← getSome (table.withFailureBudget (1/100000000000000 : ℚ))
    "Gaussian setup did not certify its preselected failure allowance"
  ensure (profile.allowance == (1/100000000000000 : ℚ) && profile.table.entries.length == 1024)
    "Gaussian setup changed its selected error allowance"
  ensure ((table.withFailureBudget 0).isNone)
    "finite Gaussian setup claimed zero tail failure"
  let mean ← getOk (Input.parseNumber "2")
  let scale ← getOk (Input.parseNumber "3")
  for block in table.entries do
    let value := block.value
    ensure (Numeric.rationalValue (GaussianFloat.rationalToFloat value) == some value)
      "sparse Gaussian midpoint is not represented exactly by its dyadic Float conversion"
    let c ← getSome (GaussianFloat.certify mean scale (some value))
      "sparse Gaussian affine midpoint unexpectedly overflowed"
    ensure (c.radius == 0 && c.reference == 2+3*value)
      "sparse Gaussian affine certificate changed its exact dyadic arithmetic"
  let source := Sampler.standardNormal profile
  ensure (GaussianBlocks.mappedFailureCount table
    (fun q => Numeric.certify (GaussianFloat.affineNumber mean scale q)) == failures)
    "exact sparse IEEE failure accounting changed a finite affine profile"
  let largeScale ← getOk (Input.parseNumber "1e308")
  let overflowCount := GaussianBlocks.mappedFailureCount table
    (fun q => Numeric.certify (GaussianFloat.affineNumber mean largeScale q))
  ensure (failures < overflowCount && overflowCount < config.cells)
    "sparse Gaussian arithmetic overflow was erased from its exact failure probability"
  let seed : Generator := ⟨0⟩
  let (draw, state) ← getOk (source.program.run seed)
  let q ← getSome draw "full-word Gaussian fixture fell into an uncovered cell"
  ensure (state == seed.next.2 && q == (153/128 : ℚ))
    "full-word Gaussian sampling changed its random-word consumption or tail cutoff"
  let (affine, affineState) ← getOk ((GaussianFloat.affineSampler mean scale config.radius source.toSampler).program.run seed)
  let c ← getSome affine "sparse affine Gaussian fixture failed"
  ensure (c.reference == 2+3*q && c.radius == 0 && affineState == state)
    "sparse Gaussian affine adapter changed the source or its numerical certificate"
  let zero ← getOk (Input.parseNumber "0")
  let (constant, unchanged) ← getOk ((GaussianFloat.affineSampler mean zero config.radius source.toSampler).program.run seed 0)
  let z ← getSome constant "zero-scale sparse Gaussian failed"
  ensure (z.reference == 2 && unchanged == seed)
    "zero-scale sparse Gaussian consumed randomness"
  ensure ((GaussianBlocks.output table (⟨0, config.positive⟩ : Fin config.cells)).isNone)
    "sparse Gaussian silently retained an unbounded extreme tail cell"
  let (successful, finalState) ← getOk
    ((Program.foldSamples 10000 source.program
      (fun (count : Nat) value => count + if value.isSome then 1 else 0) 0).run seed)
  let expectedState := (10000*11400714819323198485)%18446744073709551616
  ensure (successful == 10000 && finalState.state.toNat == expectedState)
    "streaming full-word Gaussian execution changed its source protocol or successful fixture"

private def pairwiseExecution : IO Unit := do
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  for i in [:3] do
    for j in [:3] do
      if hi : i < 3 then
        if hj : j < 3 then
          if i != j then
            let mut counts := Array.replicate 9 (0 : Nat)
            for a in [:3] do
              for b in [:3] do
                if ha : a < 3 then
                  if hb : b < 3 then
                    let seed : Fin 3 × Fin 3 := (⟨a, ha⟩, ⟨b, hb⟩)
                    let x := PairwiseGenerator.index seed ⟨i, hi⟩
                    let y := PairwiseGenerator.index seed ⟨j, hj⟩
                    counts := counts.modify (3*x.val+y.val) (·+1)
            ensure (counts.all (· == 1)) "pairwise finite seed law lost exact uniformity"
  let data : Fin 3 → ℚ := fun i => if i.val == 0 then 1 else if i.val == 1 then 3 else 8
  let mut total : ℚ := 0
  let mut squared : ℚ := 0
  for a in [:3] do
    for b in [:3] do
      if ha : a < 3 then
        if hb : b < 3 then
          let seed : Fin 3 × Fin 3 := (⟨a, ha⟩, ⟨b, hb⟩)
          let value := PairwiseGenerator.evaluate MeanOps.rational 3 (by decide) data seed
          total := total+value
          squared := squared+(value-4)^2
          let x := PairwiseGenerator.index seed (⟨0, by decide⟩ : Fin 3)
          let y := PairwiseGenerator.index seed (⟨1, by decide⟩ : Fin 3)
          let z := PairwiseGenerator.index seed (⟨2, by decide⟩ : Fin 3)
          ensure ((x.val+z.val)%3 == (2*y.val)%3)
            "affine generator no longer has its documented dependent triple relation"
  ensure (total/9 == 4 && squared/9 == (26/9 : ℚ))
    "actual finite-seed mean has an incorrect expectation or variance"
  letI : Fact (Nat.Prime 10007) := ⟨by norm_num⟩
  let largeSeed : Fin 10007 × Fin 10007 := (⟨1, by decide⟩, ⟨2, by decide⟩)
  ensure (PairwiseGenerator.evaluate MeanOps.rational 10000 (by decide)
    (fun _ : Fin 10007 => (1 : ℚ)) largeSeed == 1)
    "large finite-seed evaluation changed a constant observation"

private def splitMixInverse : IO Unit := do
  for n in [:10000] do
    let word := UInt64.ofNat (n*11400714819323198485)
    ensure (SplitMix.mixEquiv.symm (Generator.mix word) == word)
      "SplitMix64 inverse failed on a wrapped word"
    ensure (Generator.mix (SplitMix.mixEquiv.symm word) == word)
      "SplitMix64 mixer failed the inverse's other direction"
    let (first, state) := Generator.next ⟨word⟩
    ensure (first != (Generator.next state).1)
      "actual consecutive full words violated the proved non-collision law"
  let inverse := Bitwise.xorRight 8 3 (by decide)
  for n in [:256] do
    let word := BitVec.ofNat 8 n
    ensure (decide (inverse.symm (inverse word) = word))
      "small xor-shift permutation lost a word"

private def medianAmplification : IO Unit := do
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let data : Fin 3 → ℚ := fun i => if i.val == 0 then 1 else if i.val == 1 then 3 else 8
  let mut bad := 0
  for encoded in [:729] do
    let seeds : Fin 3 → Fin 3 × Fin 3 := fun i =>
      let digit := encoded/(9^i.val)
      (⟨(digit/3)%3, Nat.mod_lt _ (by decide)⟩, ⟨digit%3, Nat.mod_lt _ (by decide)⟩)
    let result := PairwiseGenerator.medianEvaluate 1 MeanOps.rational 3 (by decide) data seeds
    ensure (result == 1 || result == 3 || result == 4 || result == 8)
      "median of finite-seed block means left its support"
    if 4 ≤ |result-4| then bad := bad+1
  ensure (bad == 25) "exhaustive three-block median failure count changed from 25/729"
  let tied : Fin 5 → ℚ := fun i => if i.val == 0 || i.val == 2 then 9 else if i.val == 1 then 1 else 2
  ensure (Statistics.median 2 tied == 2) "merge-sort median discarded repeated observations"
  let (result, state) ← getOk ((PairwiseGenerator.medianEstimate 1 MeanOps.rational 3
    (by decide) data).run ⟨42⟩)
  ensure (result == 1 || result == 3 || result == 4 || result == 8)
    "native median runner left the proved finite support"
  ensure (state.state.toNat == (42+6*11400714819323198485)%18446744073709551616)
    "median block seeding reused, reordered or skipped a seed digit"
  let _ : Fact (Nat.Prime 10007) := ⟨by norm_num⟩
  let seeds : Fin 41 → Fin 10007 × Fin 10007 := fun i =>
    (⟨(i.val+1)%10007, Nat.mod_lt _ (by decide)⟩,
      ⟨(13*i.val+2)%10007, Nat.mod_lt _ (by decide)⟩)
  let largeData : Fin 10007 → ℚ := fun i => (i.val%17 : Nat)
  let large := PairwiseGenerator.medianEvaluate 20 MeanOps.rational 10000 (by decide) largeData seeds
  ensure (799/100 ≤ large && large ≤ 801/100)
    "410000 finite-seed observations changed the large median fixture"
  IO.println s!"Median seed fixture: 25/729 failures; large run: 41 blocks × 10000 observations; median {large}"

private def adaptiveGaussianExecution : IO Unit := do
  let profile ← getSome (GaussianBlocks.standardConfig.build.withFailureBudget (1/100000000000000))
    "adaptive Gaussian setup failed its source allowance"
  let source := Sampler.standardNormal profile
  let initialNumber ← getOk (Input.parseNumber "1")
  let initialCertificate ← getSome (Numeric.certify initialNumber) "adaptive initial value failed IEEE decoding"
  let initial := Numeric.Budget.Value.ofCertificate initialCertificate
  let eta ← getOk (Input.parseNumber "0.1")
  let scaleCertificate ← getSome (Numeric.certify eta) "adaptive noise scale failed IEEE decoding"
  let scale := Numeric.Budget.Value.ofCertificate scaleCertificate
  let plan : Numeric.Budget.Plan := ⟨1/1000000000000, by norm_num⟩
  if heta : 0 ≤ eta.rational then
    let algorithm := Optimization.GaussianExecution.sampler plan 1000000000000 (by decide)
      eta heta scale (scaleCertificate.reference : ℝ) (Numeric.Budget.Value.ofCertificate_related _)
      (1/128) (by norm_num) initial (initialCertificate.reference : ℝ)
      (Numeric.Budget.Value.ofCertificate_related _) source.toSampler 10000
    let (result, state) ← getOk (algorithm.program.run ⟨42⟩)
    let (first, current) ← getSome result "adaptive Gaussian optimizer exhausted a guard"
    ensure (first.floating.toBits == initial.floating.toBits && current.floating.isFinite)
      "adaptive Gaussian optimizer changed its remembered initial state or became nonfinite"
    ensure (current.floating.toBits.toNat == 4602939353086472833 && state.state.toNat == 6269817706955863162)
      "adaptive Gaussian trajectory disagrees with the independent host fixture"
    ensure (current.radius.den ≤ 1000000000000 && current.radius < 1)
      "fixed-grid adaptive radii lost their bounded denominator or useful finite interval"
    ensure ((Optimization.GaussianExecution.nativeStep plan 1000000000000 (by decide)
      eta heta scale (1/128) (by norm_num) 0 (some (initial,initial)) none).isNone)
      "adaptive optimizer swallowed an uncovered Gaussian sample"
    ensure ((Optimization.GaussianExecution.nativeStep ⟨0, le_rfl⟩ 1000000000000 (by decide)
      eta heta scale (1/128) (by norm_num) 0 (some (initial,initial)) (some 0)).isNone)
      "zero arithmetic allowance accepted the inexact decimal learning rate"
    ensure ((Optimization.GaussianExecution.nativeStep plan 1000000000000 (by decide)
      eta heta scale (1/128) (by norm_num) 1 none (some 0)).isNone)
      "adaptive numerical failure was not absorbing"
    IO.println s!"Adaptive Gaussian fixture: {formatFloat current.floating}; radius {current.radius}"
  else throw (IO.userError "positive adaptive rate parsed as negative")
  let hugeNumber ← getOk (Input.parseNumber "1e308")
  let huge ← getSome (Numeric.certify hugeNumber) "finite extreme initial value failed decoding"
  ensure ((Optimization.GaussianExecution.gradientValue plan (Numeric.Budget.Value.ofCertificate huge)).isNone)
    "overflow in the nonlinear gradient received a finite certificate"

private def compilerMachine : IO Unit := do
  let data : Fin 2 → Float := fun i => if i.val == 0 then 1.0 else 3.0
  let initial : Stochastic.Verification.Machine.State := ⟨[], ⟨42⟩⟩
  let source := Stochastic.Verification.Machine.meanSource 2 6
  let result ← getOk (Stochastic.Verification.Machine.run (by decide) data 128
    (Stochastic.Verification.Machine.compile source) initial)
  let (native, state) ← getOk ((sampleMean MeanOps.floating 6 (by decide) 2 (by decide) data).run ⟨42⟩)
  ensure (result.stack.map Float.toBits == [native.toBits] && result.generator == state)
    "source compiler changed native sample mean arithmetic or draw order"
  let left : Stochastic.Verification.Machine.Source 2 := .binary .add
    (.binary .add (.constant 1e16) (.constant (-1e16))) (.constant 1.0)
  let right : Stochastic.Verification.Machine.Source 2 := .binary .add
    (.constant 1e16) (.binary .add (.constant (-1e16)) (.constant 1.0))
  let l ← getOk (Stochastic.Verification.Machine.run (by decide) data 128
    (Stochastic.Verification.Machine.compile left) initial)
  let r ← getOk (Stochastic.Verification.Machine.run (by decide) data 128
    (Stochastic.Verification.Machine.compile right) initial)
  ensure (l.stack.map Float.toBits == [(1.0 : Float).toBits] && r.stack.map Float.toBits == [(0.0 : Float).toBits])
    "source compiler incorrectly reassociated floating-point addition"
  ensureError (Stochastic.Verification.Machine.step (by decide) data 128 (.binary .add) initial)
    "stack-machine underflow was accepted"
  ensureError (Stochastic.Verification.Machine.step (by decide) data 0 .sample initial)
    "stack-machine sampling failure was swallowed"
  let after : Stochastic.Verification.Machine.State := ⟨[1.0], initial.generator⟩
  let altered : Stochastic.Verification.Machine.State := ⟨[2.0], initial.generator⟩
  ensure (Stochastic.Verification.Machine.checkTrace (by decide) data 128 [.push 1.0] initial [after] after)
    "valid chronological machine trace was rejected"
  ensure (!Stochastic.Verification.Machine.checkTrace (by decide) data 128 [.push 1.0] initial [altered] altered)
    "changed machine output was accepted as a valid trace"
  ensure (!Stochastic.Verification.Machine.finiteState ⟨[Float.nan], initial.generator⟩ &&
    !Stochastic.Verification.Machine.finiteState ⟨[Float.inf], initial.generator⟩)
    "execution-witness finite-state guard accepted NaN or infinity"

private def structuralVerification : IO Unit := do
  let terms : List Stochastic.Verification.Term := [
    .bvar 3, .sort (.imax (.succ .zero) (.max (.param `u) .zero)),
    .const (Lean.Name.num `Example 7) [.param `u, .succ .zero], .nat 17, .string "escaped\\\"name",
    .app (.const `id []) (.nat 5), .lam (.sort .zero) (.bvar 0),
    .forallE (.sort .zero) (.bvar 0), .letE (.sort .zero) (.nat 0) (.bvar 0),
    .proj `Example 2 (.const `value [])]
  for term in terms do
    ensure (decide (Stochastic.Verification.Term.decode term.encode = some term))
      "logical term codec lost a constructor or name component"
    ensure (decide (Stochastic.Verification.Term.ofLean term.toLean = some term))
      "Lean expression correspondence lost a logical constructor"
    ensure (Stochastic.Verification.kernelExprEq term.toLean term.toLean)
      "proved cache equality missed a closed logical constructor"
  let first := Lean.Expr.lam `x (.sort .zero) (.bvar 0) .default
  let alpha := Lean.Expr.lam `y (.sort .zero) (.bvar 0) .implicit
  ensure (decide (Stochastic.Verification.Term.ofLean first = Stochastic.Verification.Term.ofLean alpha))
    "logical comparison retained binder display names or annotations"
  ensure (Stochastic.Verification.supportedKernelExprEq first alpha &&
    !Stochastic.Verification.supportedKernelExprEq first (.lam `x (.sort .zero) (.bvar 1) .default) &&
    !Stochastic.Verification.supportedKernelExprEq (.fvar ⟨`free⟩) (.fvar ⟨`free⟩) &&
    Stochastic.Verification.supportedKernelExprEq (.mdata {} first) first)
    "proved cache equality accepted a changed term or an unsupported cache key"
  ensure ((Stochastic.Verification.Term.ofLean (.fvar ⟨`free⟩)).isNone &&
    (Stochastic.Verification.Term.ofLean (.mvar ⟨`hole⟩)).isNone &&
    (Stochastic.Verification.Universe.ofLean (.mvar ⟨`universeHole⟩)).isNone)
    "logical comparison accepted an open expression or universe"
  let graph : Array Stochastic.Verification.Node := #[.const `f [], .nat 3, .app 0 1]
  ensure (Stochastic.Verification.checkGraph graph &&
    decide (Stochastic.Verification.decodeGraph graph 3 2 =
      some (.app (.const `f []) (.nat 3)))) "topological logical graph did not decode its root"
  ensure (!Stochastic.Verification.checkGraph #[.app 0 0] &&
    !Stochastic.Verification.checkGraph #[.proj `f 0 1])
    "cyclic or out-of-range logical graph was accepted"
  let witnesses : Array Lean.Expr := #[.const `f [], .lit (.natVal 3),
    .app (.const `f []) (.lit (.natVal 3))]
  ensure (Stochastic.Verification.checkWitnessGraph graph witnesses &&
    Stochastic.Verification.checkRootWitness graph witnesses
      (.mdata {} (.app (.const `f []) (.lit (.natVal 3)))) 2)
    "checked graph lost its actual source expression provenance"
  ensure (!Stochastic.Verification.checkWitnessGraph graph
      #[.const `f [], .lit (.natVal 4), .app (.const `f []) (.lit (.natVal 3))] &&
    !Stochastic.Verification.checkWitnessGraph graph #[] &&
    !Stochastic.Verification.checkRootWitness graph witnesses (.lit (.natVal 4)) 1 &&
    !Stochastic.Verification.checkRootWitness graph witnesses (.lit (.natVal 3)) 99)
    "source provenance checks accepted a corrupt witness, cache index or root"
  let row : Stochastic.Verification.Row := ⟨`statement, [], 2, 0, some 1, []⟩
  ensure (Stochastic.Verification.checkRow row row &&
    !Stochastic.Verification.checkRow row ⟨`statement, [], 2, 1, some 1, []⟩)
    "logical declaration comparison accepted a changed theorem statement"
  for n in [:10000] do
    let k := Concentration.countEpoch n
    ensure (2^k ≤ n+1 && n+1 < 2^(k+1)) "stitched positive-count epoch is off by one"

private def generalOptimization : IO Unit := do
  let seed : Generator := ⟨0⟩
  let data : Fin 2 → Optimization.L1.RationalVector 2 := fun i => _root_.Vector.ofFn (fun j =>
    if i.val == 0 then (if j.val == 0 then 1 else -1)
    else (if j.val == 0 then 3 else 1))
  let (vector, state) ← getOk
    ((Optimization.L1.run (by decide) data (fun _ => 1/2) 2 (_root_.Vector.replicate 2 0)).run seed)
  ensure (vector.get ⟨0, by decide⟩ == 1 && vector.get ⟨1, by decide⟩ == 0 &&
    state == seed.next.2.next.2) "vector subgradient descent changed its adaptive update"
  let (scalar, scalarState) ← getOk
    ((Optimization.Nonconvex.run (fun _ => 1/2) 2 1).run seed)
  ensure (scalar == (1/2 : ℚ) && scalarState == state)
    "nonconvex stochastic descent changed its gradient oracle or update"
  let (large, _) ← getOk
    ((Optimization.L1.run (by decide) data (fun _ => 1/16) 10000 (_root_.Vector.replicate 2 0)).run seed)
  ensure (large.get ⟨0, by decide⟩ ≤ 3 && -1 ≤ large.get ⟨1, by decide⟩ && large.get ⟨1, by decide⟩ ≤ 1)
    "large vector run changed its stable coordinate updates"

private def numericalBudgets : IO Unit := do
  let tenth ← getOk (Input.parseNumber "0.1")
  let fifth ← getOk (Input.parseNumber "0.2")
  let a ← getSome (Numeric.certify tenth) "finite decimal input was not decoded"
  let b ← getSome (Numeric.certify fifth) "finite decimal input was not decoded"
  let va := Numeric.Budget.Value.ofCertificate a
  let vb := Numeric.Budget.Value.ofCertificate b
  ensure ((Numeric.Budget.add ⟨0, le_rfl⟩ va vb).isNone)
    "zero local budget accepted an inexact binary64 addition"
  let allowance : ℚ := 2000/(2^52 : ℚ)
  let plan : Numeric.Budget.Plan := ⟨allowance, by norm_num [allowance]⟩
  let result ← getSome (Numeric.Budget.foldAdd plan Numeric.Budget.zero (List.replicate 10000 va))
    "planned Float summation unexpectedly exhausted its numerical budget"
  ensure (result.radius == 10000*(va.radius+allowance) &&
    |result.represented-1000| ≤ result.radius && result.floating.isFinite)
    "loop budget does not cover the actual Float summation error"
  let denominator ← getOk (Input.parseNumber "10000")
  let dc ← getSome (Numeric.certify denominator) "exact denominator did not decode"
  let divisor := Numeric.Budget.Value.ofCertificate dc
  if hd : divisor.represented ≠ 0 then
    let output ← getSome (Numeric.Budget.divideExact plan result divisor hd)
      "planned division exhausted its numerical budget"
    ensure (|output.represented-1/10| ≤ output.radius)
      "apriori numerical mean budget did not cover the actual IEEE result"
  else throw (IO.userError "nonzero denominator decoded as zero")
  ensure ((Numeric.Budget.finish plan Float.inf 0 0 le_rfl).isNone)
    "infinite Float result received a finite numerical certificate"
  ensure ((Numeric.Budget.checkRange 1000 result).isNone &&
    (Numeric.Budget.checkRange 1001 result).isSome)
    "range guard ignored the declared finite range"
  let count ← getSome (Numeric.Budget.Count.checked 10000) "exact sample count failed its IEEE check"
  let data : Dataset Numeric.Budget.Value := ⟨#[va, va], by simp⟩
  let (mean, state) ← getOk
    ((Numeric.Budget.estimate plan plan 10000 (by decide) count data.values.size data.nonempty data.get).run
      ⟨42⟩)
  let mv ← getSome mean "streaming budgeted mean exhausted its numerical allowance"
  let expectedState := (42+10000*11400714819323198485)%18446744073709551616
  ensure (|mv.represented-1/10| ≤ Numeric.Budget.meanRadius plan plan va.radius &&
    mv.radius == Numeric.Budget.meanRadius plan plan va.radius &&
    state.state.toNat == expectedState)
    "budgeted stochastic mean changed its pre-execution interval or source protocol"
  ensure ((Numeric.Budget.Count.checked 9007199254740993).isNone)
    "inexact large sample count received an exact-divisor certificate"
  let _ : Fact (Nat.Prime 10007) := ⟨by norm_num⟩
  let finiteSeed : Fin 10007 × Fin 10007 := (⟨1, by decide⟩, ⟨2, by decide⟩)
  let seeded ← getSome (PairwiseGenerator.Budgeted.estimate plan plan 10000 (by decide) (by decide)
    count (fun _ : Fin 10007 => va) finiteSeed)
    "finite-seed budgeted Float mean exhausted its preselected allowance"
  ensure (seeded.represented == mv.represented && seeded.radius == mv.radius &&
    |seeded.represented-1/10| ≤ Numeric.Budget.meanRadius plan plan va.radius)
    "finite-seed Float observable changed its numerical invariant"

private def sourceLawProfiles : IO Unit := do
  let integerWeights : Array Nat := #[7, 2, 1, 0]
  let profiles : List (ℚ × ℚ) := [(0, 1), (1 / 2, 13 / 20), (1, 9 / 20), (2, 1 / 5), (4, 0)]
  for (scale, expected) in profiles do
    if hg : 0 ≤ scale then
      let certificate := StochasticTests.SeedLaws.fourCertificate scale hg
      ensure (certificate.slack == expected) "sparse source profile changed its exact rational fixture"
      let mut exhaustiveSlack : ℚ := 0
      for mask in [:16] do
        let mut weightTotal := 0
        let mut cardinality := 0
        for i in [:4] do
          if (mask / 2 ^ i) % 2 == 1 then
            weightTotal := weightTotal + integerWeights[i]!
            cardinality := cardinality + 1
        let actual : ℚ := (weightTotal : ℚ) / 10
        let ideal : ℚ := (cardinality : ℚ) / 4
        exhaustiveSlack := max exhaustiveSlack (actual - scale * ideal)
        ensure (actual ≤ scale * ideal + certificate.slack)
          "source certificate failed an exhaustively enumerated event"
      ensure (exhaustiveSlack == certificate.slack)
        "sparse positive-part certificate disagrees with exhaustive all-event optimization"
      ensure (certificate.bound (1 / 4) == min 1 (scale / 4 + expected))
        "source certificate changed the executable capped algorithm bound"
    else throw (IO.userError "invalid nonnegative source-profile fixture")
  let certificate := SeedLaw.sparseCertificate (SparseLaw.pointMass (42 : UInt64)) 1 (by norm_num)
  ensure (certificate.slack == 1 - (1 / 18446744073709551616 : ℚ))
    "a deterministic seed source acquired an unjustified uniform law"
  let composed := certificate.compose SeedLaw.uniformCertificate
  ensure (composed.bound (1 / 1000) == certificate.bound (1 / 1000))
    "composition with the exact reference changed the source bound or failed native erasure"

private def entropyCodec : IO Unit := do
  let bytes : ByteArray := ⟨#[0, 1, 2, 3, 4, 5, 6, 7]⟩
  let seed ← getOk (Entropy.decode bytes)
  ensure (seed.toNat == 506097522914230528 && (Entropy.encode seed).data == bytes.data)
    "entropy codec changed its independently specified little-endian fixture"
  for word in ([0, 1, 42, 506097522914230528, 18446744073709551615] : List UInt64) do
    let decoded ← getOk (Entropy.decode (Entropy.encode word))
    ensure (decoded == word) "entropy codec failed a boundary round trip"
  for length in [0, 1, 2, 3, 4, 5, 6, 7, 9, 16] do
    ensureError (Entropy.decode ⟨Array.replicate length 0⟩)
      "entropy codec silently accepted an incorrect byte count"
  let injected ← Entropy.fromSource (fun requested => do
    ensure (requested.toNat == 8) "entropy reader requested the wrong byte count"
    pure bytes)
  ensure (injected == seed) "entropy reader changed its checked byte codec"
  let shortRejected ← try
    let _ ← Entropy.fromSource (fun _ => pure ⟨#[0, 1]⟩)
    pure false
  catch error => pure (error.toString.endsWith "exactly eight bytes")
  ensure shortRejected "short entropy read did not propagate its diagnostic"
  let failurePropagated ← try
    let _ ← Entropy.fromSource (fun _ => throw (IO.userError "injected entropy failure"))
    pure false
  catch error => pure (error.toString.endsWith "injected entropy failure")
  ensure failurePropagated "entropy reader failure was replaced with a fallback seed"
  let config ← getOk (CLI.parseArgs ["mean", "unused", "--seed", "random"])
  let data ← getOk (Input.parseData "1\n3\n")
  ensure config.randomSeed "CLI omitted the explicit entropy request"
  ensureError (CLI.evaluateReport config data) "pure evaluation silently used seed 42 for an entropy request"
  let explicit ← getOk (CLI.parseArgs ["mean", "unused", "--seed", "random", "--seed", "123"])
  ensure (!explicit.randomSeed && explicit.seed.toNat == 123 && explicit.seedSource == .fixed)
    "an explicit final seed did not override the entropy request"

private def genericIIDVector : IO Unit := do
  let result := (Program.iid 64 Program.coin).run ⟨42⟩
  match result with
  | .error _ => throw (IO.userError "generic IID vector unexpectedly failed")
  | .ok (values, generator) =>
    let array := Array.ofFn values
    let mut mask : UInt64 := 0
    for i in [:64] do
      if array[i]! then mask := mask ||| ((1 : UInt64) <<< i.toUInt64)
    ensure (array.size == 64 && mask == 18309777646115412668 &&
      generator.state == 10222729562012190058)
      "generic IID vector changed the independently computed 64-coin fixture"

private def binaryFieldArithmetic : IO Unit := do
  let vectors : List (Nat × Nat × Nat) := [
    (0, 4294967295, 0), (1, 4294967295, 4294967295), (2147483648, 2, 4194311),
    (4294967295, 4294967295, 2866106366), (305419896, 2882400001, 2627676991),
    (4275878552, 1985229328, 1876437631), (4194311, 2147483648, 2157983751)]
  for (a,b,expected) in vectors do
    ensure ((BinaryField.multiply (BitVec.ofNat 32 a) (BitVec.ofNat 32 b)).toNat == expected)
      "binary field product differs from independent carryless polynomial reduction"
  let source := StochasticTests.BinaryResearch.boundaryWords
  let points : List (Nat × Nat) := [
    (0,4294967295), (1,4294967294), (2,4286578673), (3,4286578672),
    (12345,855500218), (4294967295,13419860)]
  for (point,expected) in points do
    if h : point < BinaryGenerator.cardinal then
      ensure ((BinaryGenerator.seededIndex source ⟨point,h⟩).val == expected)
        "native binary polynomial stream differs from independent Horner reduction"
    else throw (IO.userError "invalid binary counter fixture")

private def exactCertification : IO Unit := do
  ensure (BinomialCDF.integerEvaluate 4 1 (1/2) == 5/16)
    "integer binomial evaluator differs from the independent finite expansion"
  ensure (BinomialCDF.integerEvaluate 16 4 (1/3) == 180224/531441)
    "integer binomial evaluator lost its common denominator"
  let points := ClopperPearson.interval 4 1 (1/20) 16
  ensure (points.lower == 49243/65536 && points.upper == 12311/16384)
    "native exact Clopper-Pearson bracket differs from independent bisection"
  ensure (points.upper-points.lower == 1/(2 : ℚ)^16)
    "Clopper-Pearson bracket width differs from its proof"
  ensure (ClopperPearson.upper 0 0 (1/20) 16 == 1 &&
    ClopperPearson.upper 16 16 (1/20) 16 == 1)
    "zero-trial or all-failure endpoint incorrectly certifies a subunit probability"
  ensure ((SeededTrials.nativeCount 3 2 StochasticTests.Certification.trial
    StochasticTests.Certification.source).val == 3)
    "native trials did not use chronological disjoint blocks"

private def frequencySketch : IO Unit := do
  let data := StochasticTests.Sketch.data
  let words := StochasticTests.Sketch.words
  let sums := AMS.stream (AMS.keys 3 words) data
  ensure (sums.toList == [-5,3,-7] && AMS.fromAccumulators sums == 83/3)
    "AMS streaming result differs from independent polynomial convolution"
  let repeated : List AMS.Key := List.replicate 129 ⟨4294967295,by decide⟩
  ensure (AMS.estimate 3 repeated words == 16641)
    "repeated keys did not reuse one sign per row"
  let points := AMS.interval (AMS.fromAccumulators sums) (1/2)
  ensure (points.lower == 166/9 && points.upper == 166/3)
    "exact AMS relative-error interval changed"
  ensureError (CLI.Sketch.plan {path := "unused",rows := 0}) "zero-row plan was accepted"
  ensureError (CLI.Sketch.plan {path := "unused",epsilon := 1}) "singular interval plan was accepted"

private def bufferedBitInterpreter : IO Unit := do
  let calls ← IO.mkRef (0 : Nat)
  let reader : USize → IO ByteArray := fun request => do
    ensure (request.toNat == 8) "buffered reader requested a partial or oversized word"
    calls.modify (fun count => count+1)
    return Entropy.encode 18446744073709551615
  let (pureResult,pureBuffer) ← BitProgram.executeFromSource (.pure 7 : BitProgram Nat 100) reader
  ensure (pureResult == (7,0) && pureBuffer.requests == 0 && (← calls.get) == 0)
    "pure branch consumed entropy"
  let (first,buffer) ← BitProgram.executeFromSource StochasticTests.Sketch.early reader
  let (second,buffer) ← BitProgram.executeFromSource StochasticTests.Sketch.early reader buffer
  ensure (first == (7,1) && second == (7,1) && buffer.offset.val == 2 &&
    buffer.requests == 1 && (← calls.get) == 1)
    "buffered short branch discarded unused bits or overread its query budget"
  let emptyReader : USize → IO ByteArray := fun _ => pure ByteArray.empty
  let mut failed := false
  try
    let _ ← BitProgram.executeFromSource StochasticTests.Sketch.early emptyReader
    pure ()
  catch _ => failed := true
  ensure failed "short entropy read silently supplied a bit"

private def exactFloatBernoulli : IO Unit := do
  let calls ← IO.mkRef (0 : Nat)
  let reader : USize → IO ByteArray := fun request => do
    ensure (request.toNat == 8) "Bernoulli requested a partial entropy word"
    calls.modify (fun n => n+1)
    return Entropy.encode 0
  for probability in [0.0,FloatBernoulli.negativeZero,1.0] do
    let ((value,cost),buffer) ← FloatBernoulli.executeFromSource probability reader
    ensure (cost == 0 && buffer.requests == 0 && value == (probability == 1.0))
      "endpoint Bernoulli consumed entropy or returned a wrong value"
  ensure ((← calls.get) == 0) "endpoint Bernoulli queried the entropy source"
  for probability in [Float.nan,Float.inf,-Float.inf,-0.5,1.5] do
    let mut rejected := false
    try
      let _ ← FloatBernoulli.executeFromSource probability reader
      pure ()
    catch _ => rejected := true
    ensure rejected "invalid native Bernoulli probability was accepted"
  ensure ((← calls.get) == 0) "invalid Bernoulli probability queried entropy"
  let ((half,halfCost),buffer) ← FloatBernoulli.executeFromSource 0.5 reader
  let ((quarter,quarterCost),buffer) ← FloatBernoulli.executeFromSource 0.25 reader buffer
  ensure (half && quarter && halfCost == 1 && quarterCost == 2 && buffer.requests == 1 &&
    buffer.offset.val == 3 && (← calls.get) == 1) "dyadic comparison discarded its buffered suffix"
  let ((subnormal,subnormalCost),buffer) ← FloatBernoulli.executeFromSource (Float.ofBits 1) reader
  ensure (subnormal && subnormalCost == 1074 && buffer.requests == 17 && buffer.offset.val == 50)
    "smallest-subnormal Bernoulli lost its exact probability or bit budget"
  let ones : USize → IO ByteArray := fun _ => pure (Entropy.encode 18446744073709551615)
  let ((maximum,cost),buffer) ← FloatBernoulli.executeFromSource (Float.ofBits 4607182418800017407) ones
  ensure (!maximum && cost == 53 && buffer.requests == 1 && buffer.offset.val == 53)
    "Bernoulli immediately below one has a wrong comparison threshold"

private def exactIEEEUniform : IO Unit := do
  let zeros : EntropyVector.Words 17 := fun _ => 0
  let ones : EntropyVector.Words 17 := fun _ => 18446744073709551615
  ensure ((IEEEUniform.down zeros).toBits == 0 && (IEEEUniform.nearest zeros).toBits == 0)
    "IEEE uniform endpoint zero has wrong stored bits"
  ensure ((IEEEUniform.down ones).toBits == 4607182418800017407 &&
    (IEEEUniform.nearest ones).toBits == 4607182418800017408)
    "IEEE uniform upper cell or nearest endpoint has wrong stored bits"
  let calls ← IO.mkRef (0 : Nat)
  let reader : USize → IO ByteArray := fun _ => do
    calls.modify (fun n => n+1)
    return Entropy.encode 18446744073709551615
  let ((first,firstCost),buffer) ← BitProgram.executeFromSource IEEEPrefixProgram.uniform reader
  let ((second,secondCost),buffer) ← BitProgram.executeFromSource IEEEPrefixProgram.uniform reader buffer
  ensure (first.toBits == 4607182418800017407 && second.toBits == first.toBits &&
    firstCost == 53 && secondCost == 53 && buffer.requests == 2 &&
    buffer.offset.val == 42 && (← calls.get) == 2)
    "entropy-efficient binary64 procedure discarded bits or returned a different law cell"
  let zeroReader : USize → IO ByteArray := fun _ => pure (Entropy.encode 0)
  let ((zero,cost),buffer) ← BitProgram.executeFromSource IEEEPrefixProgram.uniform zeroReader
  ensure (zero.toBits == 0 && cost == 1074 && buffer.requests == 17 && buffer.offset.val == 50)
    "subnormal prefix exceeded its proved worst-case budget"

private def adaptiveNativeRounding : IO Unit := do
  let initial := Float.ofBits 4841369599423283200
  let sourceWords : Array UInt64 := #[18364758544493064720,81985529216486895]
  let words : EntropyVector.Words 2 := fun i => sourceWords[i.val]'(by change i.val < 2; exact i.isLt)
  let increment : Float → ℚ := fun value => if value.toBits.toNat % 2=0 then 1/2 else 3/2
  let plan := AdaptiveRounding.sumPlan increment
  let result ← getSome (AdaptiveRounding.executeSum increment words 4 initial)
    "adaptive checked Float sum unexpectedly failed"
  ensure (result.toBits.toNat == 4841369599423283202 && result.isFinite)
    "adaptive rounding differs from the independent rational and carryless reference"
  let trace := (plan.program 4 initial).trace (NativeEven.counter words)
  ensure (trace.1.map (fun item => (item.1.val,item.2.val)) ==
      [(3,1159297290),(2,3424844369),(1,674426793),(0,2062062517)] &&
    trace.2.map (fun value => value.toBits) == some result.toBits)
    "adaptive rounded states changed the oracle sites, replies or final value"
  let zero ← getSome (AdaptiveRounding.executeSum increment words 0 initial)
    "zero-step checked Float sum failed on finite input"
  ensure (zero.toBits == initial.toBits && ((plan.program 0 initial).trace (NativeEven.counter words)).1.isEmpty)
    "zero-step adaptive execution changed the value or queried the oracle"
  for invalid in [Float.nan,Float.inf,-Float.inf] do
    ensure ((AdaptiveRounding.executeSum increment words 0 invalid).isNone &&
      (AdaptiveRounding.executeSum increment words 4 invalid).isNone &&
      ((plan.program 4 invalid).trace (NativeEven.counter words)).1.isEmpty)
      "invalid adaptive Float input was accepted or queried the oracle"
  let overflowIncrement : Float → ℚ := fun _ => 2^1025
  ensure ((AdaptiveRounding.executeSum overflowIncrement words 1 initial).isNone)
    "adaptive overflow received a finite result"

private def nativeOracleBoundary : IO Unit := do
  let cases : List (UInt64 × List Nat) :=
    [(0,[3793791033,2570937750,337326951]),
     (1,[2433363436,403206445,2202965097]),
     (18364758544493064720,[2062062517,2579987763,3170324158]),
     (18446744073709551615,[3839455607,4290534743,3524471095])]
  for (word,expected) in cases do
    let words : EntropyVector.Words 1 := fun _ => word
    let oracle := NativeEven.counter words
    let trace := OracleBoundary.distinguish.trace oracle
    ensure (trace.1.map (fun entry => entry.2.val) == expected &&
      trace.1.map (fun entry => entry.1.val) == [0,1,2] && trace.2 &&
      OracleBoundary.distinguish.run oracle)
      "three-query counter prediction differs from the independent carryless reference"
    let corrupt : Fin BinaryGenerator.cardinal → Fin BinaryGenerator.cardinal := fun point =>
      if point.val == 2 then (BitVec.ofFin (oracle point) ^^^ 1#32).toFin else oracle point
    ensure (!OracleBoundary.distinguish.run corrupt)
      "three-query prediction accepted an altered final reply"

private def hutchinsonOperators : IO Unit := do
  let cases : List (UInt64 × UInt64 × Vector ℚ 3 × List ℚ) :=
    [(0,0,#v[1,-1,1],[10,67,495]),
     (18446744073709551615,81985529216486895,#v[1,1,-1],[12,41,111]),
     (18364758544493064720,81985529216486895,#v[1,1,1],[26,207,1599])]
  for (first,second,expectedSigns,expectedProbes) in cases do
    let words : EntropyVector.Words 2 := fun i => if i.val == 0 then first else second
    let signs := Hutchinson.signsFromKey Hutchinson.Fixture.dimension (AMS.coefficients words)
    ensure (signs == expectedSigns) "Hutchinson signs differ from independent polynomial convolution"
    for steps in [1,2,3] do
      let actual := Hutchinson.sample Hutchinson.Fixture.dimension
        (Hutchinson.Fixture.operator.iterated steps) words
      ensure (actual == expectedProbes[steps-1]!)
        "sparse operator-power probe differs from independent rational matrix-vector products"
  ensure (Hutchinson.estimate 3 Hutchinson.Fixture.dimension Hutchinson.Fixture.operator
    Hutchinson.Fixture.batchSource == 16) "Hutchinson source blocks or rational average differ"
  let empty : Hutchinson.Operator 0 := Hutchinson.Operator.sparse #v[]
  ensure (Hutchinson.sample (by decide) empty (fun _ => 0) == 0)
    "zero-dimensional Hutchinson operator did not return zero"
  let cyclicRows : Vector (List (Fin 64 × ℚ)) 64 := Vector.ofFn fun i =>
    [(i,1/2),(Fin.ofNat 64 (i.val+1),1/4),(Fin.ofNat 64 (i.val+63),1/4)]
  let cyclic := Hutchinson.Operator.sparse cyclicRows
  ensure (Hutchinson.sample (by decide) (cyclic.iterated 3) (fun _ => 0) == 161/8)
    "64-coordinate sparse power differs from the independent cyclic convolution"

private def nativeGrid53Words : IO Unit := do
  for i in List.finRange 6 do
    let words := IEEEGrid53.Fixture.source i
    let value := IEEEGrid53.nativeWord words
    ensure (value.toBits == IEEEGrid53.Fixture.expected[i.val] && value.isFinite &&
      (IEEEGrid53.sample words).toBits == value.toBits)
      "upper-53-bit native sampler differs from the independent IEEE bit pattern"
  for i in List.range 128 do
    let (word,_) := (⟨i.toUInt64⟩ : Generator).next
    let words : EntropyVector.Words 1 := fun _ => word
    let value := IEEEGrid53.nativeWord words
    let reference := (word >>> 11).toFloat/9007199254740992.0
    ensure (value.toBits == reference.toBits && 0.0 ≤ value && value < 1.0)
      "upper-53-bit sampler changed the exactly representable grid point"

private def countMinHistograms : IO Unit := do
  let fixtures : List (UInt64 × Vector Nat 8 × Vector Nat 10) :=
    [(0,#v[11,7,0,0,0,0,2,12],#v[7,2,12,11,0,0,0,0,11,12]),
     (18446744073709551615,#v[0,0,0,0,0,0,0,32],#v[32,32,32,32,32,32,32,32,32,32]),
     (81985529216486895,#v[0,5,9,0,11,0,0,7],#v[7,9,9,7,0,0,0,0,11,5]),
     (18364758544493064720,#v[11,0,0,2,0,7,12,0],#v[7,2,12,11,0,0,0,0,11,12])]
  for (word,expectedBins,expectedQueries) in fixtures do
    let row := CountMin.build 3 (fun _ => word) CountMin.Fixture.entries
    ensure (row.bins == expectedBins) "Count-Min histogram differs from independent polynomial convolution"
    for i in List.finRange 10 do
      let key : CountMin.Key := ⟨i.val,by have := i.isLt; unfold BinaryGenerator.cardinal; omega⟩
      ensure (CountMin.query row key == expectedQueries[i.val])
        "Count-Min query differs from independent bucket reference"
  let direct := CountMin.buildRows 3 3 CountMin.Fixture.batchSource CountMin.Fixture.entries
  let streamed := CountMin.runRows (CountMin.initializeRows 3 3 CountMin.Fixture.batchSource) CountMin.Fixture.entries
  for row in List.finRange 3 do
    ensure (streamed[row.val].bins == direct[row.val].bins && streamed[row.val].key == direct[row.val].key)
      "Count-Min incremental rows differ from the batch histogram"
  let minima : Vector Nat 10 := #v[7,2,9,7,0,0,0,0,11,5]
  for i in List.finRange 10 do
    let key : CountMin.Key := ⟨i.val,by have := i.isLt; unfold BinaryGenerator.cardinal; omega⟩
    ensure (CountMin.minimumQuery (by decide : 0 < 3) streamed key == minima[i.val])
      "Count-Min minimum differs from independent replicated rows"
  let empty := CountMin.build 0 (fun _ => 0) []
  ensure (CountMin.query empty 0 == 0) "empty Count-Min stream did not return zero"
  let wide := CountMin.build 0 (fun _ => 0) [(0,2^80),(1,2^80)]
  ensure (CountMin.query wide 0 == 2^81) "Count-Min counter lost arbitrary-precision integer mass"

private def countSketchHistograms : IO Unit := do
  let fixtures : List (UInt64 × UInt64 × Vector Int 8 × Vector Int 10) :=
    [(0,0,#v[5,-2,0,0,-7,-8,0,0],#v[7,5,8,0,-2,0,-7,-8,-2,5]),
     (18446744073709551615,81985529216486895,#v[0,2,-5,-7,3,5,0,0],#v[7,0,3,5,0,-3,5,-5,-2,5]),
     (18364758544493064720,987654321,#v[0,0,-12,0,-2,0,2,0],#v[12,-2,-2,-2,12,-2,-2,-2,-2,12]),
     (81985529216486895,18446744073709551615,#v[-5,0,0,-7,2,0,0,-8],#v[7,0,8,0,0,2,0,-8,-2,5])]
  for (first,second,expectedBins,expectedQueries) in fixtures do
    let source : EntropyVector.Words 2 := fun i => (#v[first,second] : Vector UInt64 2)[i.val]
    let row := CountSketch.build 3 source CountSketch.Fixture.entries
    ensure (row.bins == expectedBins) "CountSketch signed histogram differs from independent polynomial convolution"
    for i in List.finRange 10 do
      let key : CountSketch.Key := ⟨i.val,by have := i.isLt; unfold BinaryGenerator.cardinal; omega⟩
      ensure (CountSketch.query row key == expectedQueries[i.val])
        "CountSketch query differs from independent bucket/sign reference"
  let direct := CountSketch.buildRows 3 3 CountSketch.Fixture.batchSource CountSketch.Fixture.entries
  let streamed := CountSketch.runRows (CountSketch.initializeRows 3 3 CountSketch.Fixture.batchSource) CountSketch.Fixture.entries
  for row in List.finRange 3 do
    ensure (streamed[row.val].bins == direct[row.val].bins && streamed[row.val].key == direct[row.val].key)
      "CountSketch incremental rows differ from the batch histogram"
  let medians : Vector Int 10 := #v[7,0,3,0,0,-2,-2,-5,-2,5]
  for i in List.finRange 10 do
    let key : CountSketch.Key := ⟨i.val,by have := i.isLt; unfold BinaryGenerator.cardinal; omega⟩
    ensure (CountSketch.medianQuery 1 streamed key == medians[i.val])
      "CountSketch median differs from independent signed rows"
  let empty := CountSketch.build 0 (fun _ => 0) []
  ensure (CountSketch.query empty 0 == 0) "empty CountSketch stream did not return zero"
  let wide := CountSketch.build 0 (fun _ => 0) [(0,2^80),(0,-(2^79 : Int))]
  ensure (CountSketch.query wide 0 == 2^79) "CountSketch counter lost arbitrary-precision signed mass"

private def polynomialMedianMeans : IO Unit := do
  let keys := PolynomialBlocks.materialize 257 1 (by decide) PolynomialMedian.Reference.source
  let floats : Fin 4 → Float := fun i => (#v[0.0,1.0,-2.0,5.0] : Vector Float 4)[i.val]
  for row in List.finRange 257 do
    ensure (keys[row.val] 0 == PolynomialMedian.Reference.keys[row.val])
      "polynomial block key differs from independent convolution and word inversion"
    let mean := BinaryMean.evaluate 2 MeanOps.rational 150 (by decide) PolynomialMedian.Fixture.data keys[row.val]
    ensure (mean == PolynomialMedian.Reference.means[row.val])
      "binary mean differs from independent per-row rational reference"
    let floating := BinaryMean.evaluate 2 MeanOps.floating 150 (by decide) floats keys[row.val]
    ensure (floating.toBits == PolynomialMedian.Reference.floatingBits[row.val] && floating.isFinite)
      "binary mean differs from independent per-row IEEE reference"
  let median := PolynomialMedian.meanEstimate 128 2 150 (by decide) (by decide)
    PolynomialMedian.Fixture.data PolynomialMedian.Reference.source
  ensure (median == PolynomialMedian.Reference.median)
    "four-word median differs from independent 257-row reference"
  let load := fun text => do
    let number ← getOk (Input.parseNumber text)
    let certificate ← getSome (Numeric.certify number) "exact numeric mean input did not decode"
    pure (Numeric.Budget.Value.ofCertificate certificate)
  let zero ← load "0"
  let one ← load "1"
  let negative ← load "-2"
  let five ← load "5"
  let numericData : Fin 4 → Numeric.Budget.Value := fun i => (#v[zero,one,negative,five] : Vector _ 4)[i.val]
  for value in [zero,one,negative,five] do
    ensure (value.radius == 0 && |value.represented| ≤ 5)
      "numeric mean inputs do not satisfy the checked range and conversion plan"
  let plan ← getSome (Numeric.IEEE.MeanPlan.checked 150 5 0) "binary mean numerical preflight rejected exact bounded inputs"
  ensure (plan.radius == 151*Numeric.IEEE.unitRoundoff*5+Numeric.IEEE.underflowAllowance)
    "binary mean numerical plan changed its roundoff radius"
  let numericMedian := PolynomialMedian.numericEstimate 128 2 150 (by decide) (by decide)
    numericData PolynomialMedian.Reference.source
  ensure (Numeric.rationalValue (Float.ofBits PolynomialMedian.Reference.floatingMedianBits) == some numericMedian)
    "floating polynomial median differs from independent IEEE median"
  let degenerate := BinaryMean.evaluate 2 MeanOps.rational 150 (by decide)
    PolynomialMedian.Fixture.data (fun _ => 7046029254386353131)
  ensure (degenerate == 0) "zero polynomial key did not preserve the fixed-source failure fixture"

public def main (args : List String) : IO UInt32 := do
  if args == ["--benchmark", "research-frontier"] then
    StochasticTests.ResearchFrontier.run
    return 0
  if args == ["--benchmark", "research-updates"] then
    StochasticTests.ResearchUpdates.run
    return 0
  if args == ["--benchmark", "median"] then
    medianAmplification
    return 0
  if args == ["--benchmark", "gaussian"] then
    adaptiveGaussianExecution
    return 0
  if args == ["--benchmark", "gaussian-sampler"] then
    GaussianNativeReference.run
    return 0
  if args == ["--benchmark", "exponential-laplace-samplers"] then
    ExponentialLaplaceNativeReference.run
    return 0
  if args == ["--benchmark", "moment-invariants"] then
    MomentInvariantNativeReference.run
    return 0
  if args == ["--benchmark", "categorical-block"] then
    CategoricalBlockNativeReference.run
    return 0
  if args == ["--benchmark", "watermark"] then
    WatermarkNativeReference.run
    WatermarkWindowNativeReference.run
    return 0
  if args == ["--benchmark", "watermark-polynomial"] then
    WatermarkPolynomialNativeReference.run
    WatermarkTokenNativeReference.run
    return 0
  if args == ["--benchmark", "speculative"] then
    SpeculativeNativeReference.run
    SpeculativeExtraNativeReference.run
    SpeculativeDualNativeReference.run
    return 0
  if args == ["--benchmark", "watermark-refined"] then
    WatermarkRefinedNativeReference.run
    WatermarkRefinedTokenNativeReference.run
    return 0
  if args == ["--benchmark", "mcmc"] then
    CFTPNativeReference.run
    CFTPSourceNativeReference.run
    CFTPUnboundedNativeReference.run
    FinitePathNativeReference.run
    FinitePathStationaryNativeReference.run
    UnbiasedMCMCNativeReference.run
    return 0
  unless args.isEmpty do
    IO.eprintln "Usage: stochastic_tests [--benchmark median|gaussian|gaussian-sampler|exponential-laplace-samplers|moment-invariants|categorical-block|watermark|watermark-polynomial|speculative|watermark-refined|mcmc|research-updates|research-frontier]"
    return 2
  let tests : List (String × IO Unit) := [
    ("exact anytime watermarks, edit power, Gibbs laws and charged PRF reductions",
      StochasticTests.ResearchFrontier.run),
    ("research source protocols, bfloat16 format references, watermark erasures and monotone cycles",
      StochasticTests.ResearchUpdates.run),
    ("SplitMix64 reference vectors", splitMixVectors),
    ("bounded sampling and rejection", samplingBoundaries),
    ("state threading and replay", sequencing),
    ("1000000-sample streaming execution", streaming),
    ("exact decimal input", decimalInput),
    ("CLI option validation", options),
    ("input and configuration resource limits", inputLimits),
    ("large-dataset population statistics", populationStatistics),
    ("rational and floating arithmetic", arithmeticBackends),
    ("actual word-seed transfer, total arithmetic, and stopping", totalFiniteExecution),
    ("17-digit floating display and IEEE round trips", floatingDisplay),
    ("IEEE decoding and computed arithmetic certificates", numericalCertificates),
    ("quadratic SGD and backend projections", gradientExecution),
    ("bounded stopping and exact reference decisions", stoppedExecution),
    ("sampling-site traces and dependent bounds", executionTrace),
    ("native rejection and word-tape agreement", wordTapeProtocol),
    ("Gaussian enclosures, coupling failures and IEEE affine outputs", gaussianExecution),
    ("sparse full-word Gaussian precision and failure mass", sparseGaussianExecution),
    ("certified continuous compilation and native erasure", compiledExecution),
    ("finite-seed pairwise law and statistical observable", pairwiseExecution),
    ("vector convex and smooth nonconvex executable updates", generalOptimization),
    ("apriori Float budgets, accumulation and range guards", numericalBudgets),
    ("SplitMix64 permutation inverses and xor shifts", splitMixInverse),
    ("finite-seed median amplification and sustained block execution", medianAmplification),
    ("history-dependent Gaussian optimization with guarded IEEE execution", adaptiveGaussianExecution),
    ("proved source compiler and chronological execution witnesses", compilerMachine),
    ("logical structural correspondence and stitched epochs", structuralVerification),
    ("sharp sparse seed-law certificates and exhaustive event profiles", sourceLawProfiles),
    ("entropy byte codec, strict failures and replay requests", entropyCodec),
    ("generic 64-coordinate IID vector lookup and replay", genericIIDVector),
    ("binary degree-32 field arithmetic and full-word counter stream", binaryFieldArithmetic),
    ("exact binomial endpoints and disjoint native trial blocks", exactCertification),
    ("four-wise AMS stream with repeated keys and exact confidence endpoints",frequencySketch),
    ("shared fair-bit interpreter, retained suffix bits and entropy-read failures",bufferedBitInterpreter),
    ("complete IEEE uniform cells and buffered prefix execution",exactIEEEUniform),
    ("exact Float Bernoulli, subnormal costs, invalid probabilities and retained bits",exactFloatBernoulli),
    ("adaptive native rounding, independent query trace and checked input failures",adaptiveNativeRounding),
    ("native three-query prediction and changed-reply rejection",nativeOracleBoundary),
    ("sparse Hutchinson operator powers, independent signs and disjoint source blocks",hutchinsonOperators),
    ("native upper-53-bit sampler, IEEE endpoint bits and low-bit erasure",nativeGrid53Words),
    ("weighted Count-Min histogram, independent bucket references and incremental rows",countMinHistograms),
    ("signed CountSketch buckets, turnstile updates and replicated medians",countSketchHistograms),
    ("four-word polynomial block median, 257 independent references and IEEE plans",polynomialMedianMeans),
    ("total IEEE Gaussian, 35 stored-bit references and exact byte-source IO",GaussianSourceTests.run),
    ("total IEEE Exponential/Laplace, 86 stored-bit references and exact byte-source IO",
      ExponentialLaplaceNativeReference.run),
    ("parameterized IEEE Exponential/Gaussian/Laplace, 274 bit references and 15 IO cases",
      ParameterizedSamplerNativeReference.run),
    ("shared continuous algorithm compiler, 16 replay/compiled/IO fixtures and 8 failures",
      ContinuousAlgorithmNativeReference.run),
    ("symbolic moment invariants, 48 exact recurrence/native/choice fixtures and 15 failure controls",
      MomentInvariantNativeReference.run),
    ("joint categorical blocks, 277 exact output/cost/buffer fixtures and 9 source/profile controls",
      CategoricalBlockNativeReference.run),
    ("watermark detector, 50 independent bits, 5 byte sources, 6 failures and 5 key groups",
      WatermarkNativeReference.run),
    ("polynomial watermark detector, 140 independent vectors/bits and 22 source/profile/registry groups",
      WatermarkPolynomialNativeReference.run),
    ("token-history watermark adapter, 4 independent references and 7 rejected profiles",
      WatermarkTokenNativeReference.run),
    ("exact stored-Float speculative decoder, 216 independent references and 17 failure/boundary groups",
      SpeculativeNativeReference.run),
    ("speculative shared-buffer continuation, 24 references and dense 150000-token vocabulary",
      SpeculativeExtraNativeReference.run),
    ("refined watermark detector, 140 independent vectors/bits and 9 source/profile groups",
      WatermarkRefinedNativeReference.run),
    ("refined token and registry detector, 16 independent/reference/profile/source groups",
      WatermarkRefinedTokenNativeReference.run),
    ("CFTP exact DDG and backward composition, 301 independent fixtures",
      CFTPNativeReference.run),
    ("CFTP checked readers and retained buffers, 34 independent groups",
      CFTPSourceNativeReference.run),
    ("CFTP unbounded DDG and source continuation, 649 independent groups",
      CFTPUnboundedNativeReference.run),
    ("sparse path coupling, 720 independent fixtures and 28 input/reader errors",
      FinitePathNativeReference.run),
    ("checked invariant path-chain powers, 70 independent fixtures and 4 input errors",
      FinitePathStationaryNativeReference.run),
    ("unbiased lag-one MCMC, 768 independent fixtures with repeated buffered and stream execution",
      UnbiasedMCMCNativeReference.run),
    ("windowed binary-key generation, 612 exact traces and nine input/reader errors",
      WatermarkWindowNativeReference.run),
    ("dual-key speculative execution and exact joint outcome/cost references", SpeculativeDualNativeReference.run),
    ("centered Gaussian vector and fixed-class confidence source references", GaussianSmoothingNativeReference.run),
    ("pilot-selected Gaussian certificates and exact-position source failures", GaussianChosenNativeReference.run),
    ("Gumbel IEEE scores, exact references and bounded large argmax", GumbelNativeReference.run),
    ("pixel smoothing quantization, certificates and source rejection", PixelNativeReference.run),
    ("weighted Gumbel speculative correction and complete-buffer references", SpeculativeGumbelNativeReference.run),
    ("automatic Gumbel or DDG speculative execution and fallback references", SpeculativeHybridNativeReference.run),
    ("Freivalds integer reference, source admission and exact oracle cost",
      StochasticTests.FreivaldsCircuit.run),
    ("fresh-bit rounding, signed IEEE endpoints and adaptive state references",
      StochasticTests.FreshPrecision.run),
    ("three-wise Walsh samplers, finite laws and all-time timeline references",
      StochasticTests.WalshThree.run)]
  let mut failures := 0
  for (name, test) in tests do
    try
      IO.println s!"RUN {name}"
      (← IO.getStdout).flush
      test
      IO.println s!"PASS {name}"
      (← IO.getStdout).flush
    catch error =>
      failures := failures + 1
      IO.eprintln s!"FAIL {name}: {error}"
  IO.println s!"{tests.length - failures}/{tests.length} runtime test groups passed"
  return if failures == 0 then 0 else 1
