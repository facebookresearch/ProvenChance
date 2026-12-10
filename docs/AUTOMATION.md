<!-- # (c) Meta Platforms, Inc. and affiliates. -->
# Measurability and conditional-law extraction

`stoch_measurability` discharges routine measurable compositions and delegates
remaining structure to `stoch_measurability_track`. The tracker constructs a Lean
proof using registered Mathlib function-property rules and the library's
countable-query, bounded-bisection and first-rung rules. Unproved propositional
leaves become named `measurability.obligation_N` goals. Lean accepts a declaration
only after every goal is proved. Unknown oracle measurability remains an obligation;
no inference rule invents a proof or assumes an oracle is measurable.

```lean
import ProvenChance

namespace Stochastic.AutomationTutorial
open MeasureTheory ProbabilityTheory

theorem adaptive_query (oracle : CountableOracle.Oracle ℝ Nat ℝ)
    (query : ℝ → Nat) (hq : Measurable query) :
    Measurable (fun x => oracle.evaluate x (query x)) := by
  stoch_measurability
  exact oracle.measurable _

end Stochastic.AutomationTutorial
```

The tactic decomposes the countable query and uses `hq`; the remaining goal is
measurability of the oracle at each fixed index. The structural search has a depth
limit of 128 and reports a failure if it exceeds it. This limit bounds tactic
search and does not weaken any accepted theorem. `stoch_integrability` remains a
routine solver; general integrability or numerical-error contracts still need
mathematical proofs.

`dependencies%` constructs a `DependentValue` and its sample provenance together.
The library's `DrivenProcess.state` uses it for each chronological innovation and
composes the state through `zip` and `map`. `sites_state` derives its footprint as
`Finset.range n`. Callers do not write the state footprint or assume the desired
transition law.

```lean
import ProvenChance

namespace Stochastic.TransitionTutorial
open MeasureTheory ProbabilityTheory

def update (pair : ℝ × ℝ) : ℝ := pair.1^2+pair.2

theorem update_measurable : Measurable update := by
  unfold update
  stoch_measurability

theorem transition (initial : ℝ) (n : Nat) (μ : Nat → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    HasCondDistrib
      (DrivenProcess.process update update_measurable initial (n+1))
      (DrivenProcess.process update update_measurable initial n)
      (ConditionalKernel.update (Kernel.const ℝ (μ n)) update)
      (Measure.infinitePi μ) :=
  DrivenProcess.transition_law _ _ initial n μ

end Stochastic.TransitionTutorial
```

`HasCondDistrib` states the complete joint-measure factorization. Its `map` rule
transports an innovation law through a measurable history-dependent update.
`ConditionalKernel.update_apply` identifies the resulting kernel at state `a` as
`(kernel a).map (fun b => update (a,b))`. In this example it depends on the observed
state through `a^2`; it is not a constant output law. On standard Borel output
spaces, `HasCondDistrib.ae_eq` identifies it with Mathlib's regular conditional
distribution almost everywhere.

`stoch_conditional` invokes these rules and proves symbolic freshness with
`stoch_sites`. `Analysis/OracleProcess` derives the conditional law of an update
that performs a state-dependent bounded oracle search. `Analysis/SGD.gradient_conditional`
uses the existing `state_fresh_independent` proof to derive the actual next-gradient
kernel. The innovation product law and measurable updates remain explicit premises.
Reusing a sample coordinate does not satisfy freshness; regression goals check that
such a derivation fails and that an unknown oracle is not silently discharged.

See [continuous programs](CONTINUOUS_ALGORITHMS.md) for mixed execution and
[verification](VERIFICATION.md) for the current certificate and its trust boundary.
