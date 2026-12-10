<!-- # (c) Meta Platforms, Inc. and affiliates. -->
# Exact speculative correction for stored Float distributions

ProvenChance provides a maximal-coupling correction step for a draft distribution
and a target distribution. It decodes finite binary64 weights into exact
rationals and normalizes those rationals once. The implementation samples the
resulting conditional distribution using the existing cached discrete
probability tree and the caller's retained entropy buffer.

For normalized target `p` and draft `q`, the ideal output law is exactly `p` and
the probability of accepting the draft is exactly `1 - TV(p,q)`. Here `TV` is
half the sum of absolute atom differences. No Float subtraction, division or
accept/reject comparison is used to approximate those probabilities. The exact
normalization still works when summing the original weights in Float would
overflow, and it preserves positive subnormal weights.

The implemented finite budget retains an explicit `none` outcome. With an
alphabet of size `M > 0` and a per-stage budget `fuel`, its complete output law,
including failure, is within

```
(2*M - 1) / 2^fuel
```

of the exact target law in probability total variation. The acceptance
probability has the same additive error bound. The all-event laws hold in both
directions; successful output is not silently conditioned on non-exhaustion.
The two-stage program consumes at most `2*fuel` actual bits and starts the
correction at the draft sampler's actual consumed prefix.

```lean
import ProvenChance

open Stochastic

def correctedToken (reader : USize → IO ByteArray) : IO
    (Option (Speculative.Outcome 3) × Nat × BitProgram.Buffer) := do
  let target : Vector Float 3 := #v[1, 2, 4]
  let draft : Vector Float 3 := #v[4, 1, 2]
  match Speculative.prepareFloat target draft 128 with
  | none => throw (IO.userError "invalid speculative profile")
  | some checked =>
    let result ← checked.toPlan.fromSource reader
    return (result.1.1, result.1.2, result.2)
```

The reader above receives one eight-byte request whenever the shared buffer
needs a new word. Passing the returned buffer to the next call retains unused
bits and the cumulative request counter. `Plan.correctFromSource` also corrects
an already produced draft token; a draft with zero probability in the declared
draft distribution is rejected explicitly without an entropy read.
`Plan.fromWholeSource` is available when the caller prefers one checked read
of the entire finite word budget. Short or long byte arrays and reader
exceptions remain failures.

Preparation checks `1 ≤ M ≤ 150000` and `fuel ≤ 4096` before decoding weights
or reading entropy. Negative weights, NaN, infinity and nonpositive totals are
rejected. Zero entries and finite subnormals are admitted. The resource profile
bounds the alphabet and the finite bit budget; it is not a claim about GPU
Gumbel kernels or an unlimited vocabulary.

The statistical reference is the declared joint law of the complete entropy
input. The library transfers the complete output contract through a source
certificate `P(E) ≤ scale*Q(E) + slack`, producing defect
`slack + scale*(2*M-1)/2^fuel`. This does not infer independent physical entropy
from a deterministic generator or a fixed seed.

The independent Fraction reference generators and their frozen fixtures are
included in `scripts/speculative_reference.py` and
`scripts/speculative_buffer_reference.py`. Each generator takes a required
`--output` path and refuses to overwrite an existing result. Native tests cover
216 reference cases through direct words, whole-byte IO and buffered IO,
16 rejected profiles/source outcomes, the 150,000-token point-mass boundary,
24 three-call shared-buffer cases, and a dense uniform 150,000-token vocabulary
with the exact 18-bit query cost.
