<!-- # (c) Meta Platforms, Inc. and affiliates. -->
# Continuous algorithms from one definition

Import `ProvenChance` and write an `Algorithm α` with ordinary Lean `do` notation and
`ieeeSample[...]` and `finiteSample[...]`. The same stored algorithm has three interpretations: `compile`
produces a finite probabilistic `Program`, `replay` executes checked chronological
four-word chunks, and `runFromSource` requests actual byte-source reads. Distribution
parameters may depend on preceding stored Float results. There is no exact-arithmetic
shadow execution.

The supported primitive tags are `Distribution.exponential`, `Distribution.gaussian`
and `Distribution.laplace`. Their parameters and full IEEE range guarantees are in
[PARAMETERIZED_SAMPLERS.md](PARAMETERIZED_SAMPLERS.md). `UniformPlan n` adds a finite
uniform draw on `Fin n`, with checked support `0 < n ≤ 2^127`. It consumes the same
four-word chunk and reduces its full 256-bit integer modulo `n`. Its ideal law is
exactly uniform; its executed law differs by at most `2^-128` in each event direction.
`UniformPlan.checked` rejects an empty or oversized support before a draw is run.
Finite values retain their `Fin n` type; they are not truncated to machine words.

## Adaptive example

This example first draws a standard Gaussian. Its sign selects either an exponential
draw of rate two or a standard Laplace draw. It returns both stored Float values.
The uniform budget proof covers every first result, including zeros and infinities.

```lean
import ProvenChance

namespace Stochastic.ContinuousTutorial
open ContinuousSampling ContinuousSampling.Algorithm
open scoped ENNReal

def normalParameters : LocationScaleQuantile.Parameters := ⟨0,⟨1,by norm_num⟩⟩
def rateTwo : PositiveParameter := ⟨2,by norm_num⟩

def adaptive : Algorithm (Float × Float) := do
  let first ← ieeeSample[Distribution.gaussian normalParameters]
  let second ← ieeeSample[if first.toBits >>> 63 == 1 then Distribution.exponential rateTwo
                          else Distribution.laplace normalParameters]
  return (first,second)

theorem adaptive_budget : Budget adaptive 2 := by
  unfold adaptive
  apply budget_bind (second := 1) (draw_budget _)
  intro first
  exact budget_map (draw_budget _) (fun second => (first,second))

theorem adaptive_error :
    LawApproximation (compile adaptive).law (idealLaw adaptive) 1
      ((2 : ENNReal)*ENNReal.ofReal (1/2^128)) := (budget_laws adaptive_budget).1

def execute : IO (Float × Float) := runFromSource adaptive IO.getRandomBytes

def certificate : LawCertificate (compile adaptive).law (idealLaw adaptive) :=
  distanceCertificate adaptive 2 adaptive_budget

end Stochastic.ContinuousTutorial
```

`execute` uses `IO.getRandomBytes`. Each draw requests exactly 32 bytes in one read;
malformed byte lengths and reader exceptions propagate immediately. The source's
physical probability law is a separate contract. `certificate` stores a rational
scale of one and slack `2 * (1 / 2^128)`; its proof fields are erased during execution.

## Mixing finite and continuous draws

The same algorithm can use a finite draw to select a continuous distribution, or
use a stored Float result to select a finite continuation. Both constructors share
`bind`, `compile`, `idealLaw`, the draw budget, and both execution paths.

```lean
import ProvenChance

namespace Stochastic.MixedTutorial
open ContinuousSampling ContinuousSampling.Algorithm
open scoped ENNReal

def choicePlan : UniformPlan 2 := ⟨by decide,by decide⟩
def parameters : LocationScaleQuantile.Parameters := ⟨0,⟨1,by norm_num⟩⟩

def mixture : Algorithm (Fin 2 × Float) := do
  let choice ← finiteSample[choicePlan]
  let value ← ieeeSample[if choice.val = 0 then Distribution.gaussian parameters
                        else Distribution.laplace parameters]
  return (choice,value)

theorem mixture_budget : Budget mixture 2 := by
  unfold mixture
  apply budget_bind (second := 1) (uniform_budget choicePlan)
  intro choice
  exact budget_map (draw_budget _) (fun value => (choice,value))

theorem mixture_error :
    LawApproximation (compile mixture).law (idealLaw mixture) 1
      ((2 : ENNReal)*ENNReal.ofReal (1/2^128)) := (budget_laws mixture_budget).1

def execute : IO (Fin 2 × Float) := runFromSource mixture IO.getRandomBytes

end Stochastic.MixedTutorial
```

## What the law means

`idealLaw` samples finite values exactly uniformly and the corresponding real
continuous laws with nearest-even binary64 rounding. It applies the same finite
and stored-Float continuations. For any
algorithm with `Budget program n`, `budget_laws` proves both all-event comparisons
between this ideal law and `(compile program).law`, with additive error `n * 2^-128`.
The induction composes one error per draw without a factor for the number of Float
states or branches. Budget arithmetic also supports sequential composition,
state-dependent bounded iteration and IID vectors.

`replay_law` proves that checked execution under the whole law of fresh four-word
chunks equals the compiled program law. The equality includes programs that consume
less than their budget on some branches. Checked replay has no dummy fuel-exhaustion
output: its `Budget` proof guarantees success and is erased.

`runWith` is the shared monadic executor used by both `runFromSource` and the
IO-free `runPure`. `runPure_replay` proves that feeding the encoded certified
chunks through the actual byte codec returns precisely `replay`, including early
return and unused input. `decodedDraw_cons` also retains malformed-byte errors.
At the primitive layer, `Distribution.sampleFromSource_eq_native` identifies
source execution with `native` applied to the common decoder;
`EntropyVector.fromReader_const` proves the complete decoder equation for a pure
reader. Full and bounded IEEE samplers expose the corresponding
`sampleFromReader_const` equations. IO devices and compiler execution remain in
the stated implementation trust boundary.

A source contract applies to the **joint chunk vector**, rather than to its separate
marginals. If `LawApproximation source fresh scale slack` holds, the actual replay law
is bounded by the ideal algorithm law with multiplier `scale` and additive error
`slack + scale * n * 2^-128`. `source_event_bound` transfers any proved ideal event
bound and caps the result at one. Correlated sources require an appropriate joint
contract.

The ideal target uses stored-Float deterministic code. Proving a real-arithmetic
optimizer's numerical error, a hardware behavior, or a cryptographic source's
computational security requires the respective additional contract.

## Verification

The public compiler comprises nine library modules under
`Stochastic/Sampling/Continuous` and the native reference module
`StochasticTests/ContinuousCompilerNative`. The test module exercises 26 fixtures
through checked replay, compiled random choices, the pure byte reader and actual
source IO. Mixed draws run in both orders, and finite support tests include zero,
oversized and the maximum 127-bit cardinality. It checks
adaptive branches, unused entropy, early return, IID vectors, state-dependent loops,
exact output bits and chronological consumption. Sixteen failure cases cover malformed
first/later reads, reader exceptions, unchecked insufficient fuel and exhausted
compiled choices in continuous and mixed programs. Independent kernel checking includes private declarations and
actual false claims about output, source words, statistical slack and query cost.

See [VERIFICATION.md](VERIFICATION.md) for whole-project certification.
