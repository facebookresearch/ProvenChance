<!-- # (c) Meta Platforms, Inc. and affiliates. -->
# Joint categorical blocks

`Stochastic.CategoricalDigits.BlockPlan` draws a complete block from one DDG
product alphabet. For positive block size `n`, its actual total bit cost `C`
satisfies

```text
n·H ≤ E[C] < n·H+2,
H ≤ E[C]/n < H+2/n.
```

`BlockPlan.redundancy` gives `E[C]/n < H+epsilon` whenever `2/n ≤ epsilon`.
`BlockPlan.streamExecution_exact` proves the full joint product law, including
zero-probability categories. `streamExecution_terminates` proves almost-sure
termination under the constructed IID fair-bit law. `streamCost` assigns
infinite cost to a divergent execution, so these expectation theorems retain
nontermination rather than conditioning on success.

The block uses the original exact integer weights, their Cartesian products,
and denominator `D^n`. It decodes the sampled product index into a materialized
vector. Its bounded and unbounded interpreters use the same bit-buffer and
byte-reader implementations as the categorical sampler. Successful execution
returns the vector, actual bit count, and remaining buffer. Malformed reads,
reader exceptions and exhaustion propagate through the IO interface.

## Library example

This complete library-only example passes strict Lean 4.36 checking:

```lean
import ProvenChance

namespace BlockTutorial
open Stochastic Stochastic.CategoricalDigits MeasureTheory
open scoped ENNReal BigOperators

def weights : Weights 3 := ⟨fun i => i.val+1,6,by decide,by decide⟩
def plan : BlockPlan 3 2 := ⟨weights,by decide,by decide,by decide⟩

example (values : Fin 2 → Fin 3) :
    FairBitStream.measure {bits | (plan.streamExecution bits).map
      (fun result => fun i : Fin 2 => result.1.1[i.val]) = some values} =
      ENNReal.ofReal (∏ i, weights.probability (values i)) :=
  plan.streamExecution_exact values

example : (∫⁻ bits, plan.streamCost bits ∂FairBitStream.measure) < ⊤ :=
  plan.finite_expected_cost

example : weights.entropy ≤
      (∫⁻ bits, plan.streamCost bits ∂FairBitStream.measure).toReal / 2 ∧
    (∫⁻ bits, plan.streamCost bits ∂FairBitStream.measure).toReal / 2 <
      weights.entropy+2/2 := plan.amortized_entropy

end BlockTutorial
```

Call `weights.prepareBlock n` to validate a native plan. For an admitted plan,
`plan.executeFromSource reader buffer` runs with a supplied byte reader and
`plan.execute buffer` uses `IO.getRandomBytes`. `plan.program fuel` and
`plan.runBudget coin fuel` expose the bounded interpreter, preserving exhausted
blocks as `none` and reporting the bits consumed.

## Allocation profile and evidence

Native preparation checks `1 ≤ n ≤ 4096`, `M ≤ 32768` and `M^n ≤ 32768` before
materializing the alphabet. The general mathematical law and entropy theorem
hold for every finite block size. The native alphabet grows exponentially for
`M ≥ 2`; this implementation does not provide efficient arbitrarily small
redundancy for a large alphabet. The existing sequential categorical CLI
continues to have the per-draw `H+2` bound. Use the block API for amortized
`H+2/n`.

The five public roots passed both pinned independent kernels, both provenance
graphs and four actual false-claim controls for **157 owned declarations** and
a **34,690-declaration closure**. The 644-artifact, 128,049,557-byte archive has
SHA-256
`06b9826cf856d2a8417c8b59b8cf5fb9c98509317816d596ae904348249b8b38`.
These are scoped proofs and actual native regressions. Final complete-project
and platform gates are separate release obligations.

The statistical source contract is the IID fair-bit law, or an explicitly
proved source-law transfer. A deterministic word tape supplies replay, and an
OS entropy read supplies execution; neither by itself proves that law.
