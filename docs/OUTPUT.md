<!-- # (c) Meta Platforms, Inc. and affiliates. -->
# CLI outcomes, schemas and limits

The executable is `provenchance`. Native applications use schema **1** in
[frontier-output.schema.json](frontier-output.schema.json); older diagnostic
`mean`/`sgd` commands use schema **3** in [output.schema.json](output.schema.json).

## Native applications

| Command | Input and options | Outcomes |
| --- | --- | --- |
| `median FILE` | One decimal per row; default 4,096 samples/block, 41 blocks, epsilon 1/4 | `estimate` or `seed_rejected` |
| `median FILE --stop-sign --checkpoints N1,N2,...` | Positive strictly increasing predeclared counts, at most 16; shared block words | `sign_conclusion`, `no_sign_conclusion`, or `seed_rejected` |
| `matrix-check FILE --dimension N` | Exactly `3*N*N` integer rows for row-major `A`, `B`, `C`; `1 <= N <= 128` | `accept_mod_prime`, `reject_mod_prime`, or `seed_rejected` |

`--seed-words random` is the default and requests all bytes once. Explicit
comma-separated UInt64 words must have exactly the required length; all words
are recorded as decimal strings for replay. Individual values must be in
`0..2^64-1`. `seed_source` distinguishes explicit vectors and system entropy.
`reference_seed_law` is `uniform_joint_uint64_vector`;
`ensemble_bound_proved: true` describes that ensemble theorem.
`bound_applies_to_this_run: false` states that the individual deterministic
output has no per-run statistical certificate. This is also false for OS
entropy: the CLI does not verify a physical source law. An explicit replay
vector can produce an error larger than the displayed ensemble radius.
`physical_source_law_proved: false` is always explicit. A fixed vector has no
newly inferred randomness law.

The decoder failure field is exact: `1-(p²/2^64)^word_count` with
`p=4294967291`. On `seed_rejected`, no estimate/accepted test is fabricated.
`median` is a median-of-means estimator of the population **mean**, rather than
an estimator of the population median. `estimator_target` is `population_mean`.
Median `successful_error_probability_bound_exact` bounds the **joint event of
returning an estimate outside the reported interval** in the whole ensemble.
It is `(8/9)^B`, and does not include decoder rejection. The interval combines
precision, input conversion, sample-count-dependent forward error and residue
bias. The report does not compute full-population mean or variance.
`vacuous_interval` is true when the total radius is at least the known absolute
represented-data range. It reports interval width; the ensemble theorem remains
valid. Successful `anytime` and `anytime-even` runs also include the flag.

Sign-grid output records every visited checkpoint and the selected count/sign
when present. `simultaneous_error_probability_bound_exact` is
`min(1,J*(8/9)^B)` for all predeclared intervals and the returned wrong sign.
The implementation stops after the first interval excluding zero; it does not
evaluate subsequent kernels. All plans are nevertheless checked before entropy
is requested. No conclusion is a separate valid outcome.

Matrix reports identify modular equality, dimension, modulus, three
matrix-vector products and false-acceptance bound `1/p`. An accepted modular
check is not a theorem of integer matrix equality; adding a multiple of `p`
to an entry can leave the check unchanged.

## Diagnostic commands

Older `mean` and `sgd` accept the documented single `--seed` and backend/protocol
options. They retain exact reference/population computations for comparison.
Their Float/certified modes measure actual discrepancy and may use exact
fallback. `ensemble_bound_proved` replaces the misleading former
`rng_law_certified` field. `--stop-within` is an oracle diagnostic; it is not
the native data-driven sign rule. See the schema for exact representation,
statistical/bias/radius and fallback fields.

## Ingestion and work limits

Files are bounded to 16 MiB, 100,000 observations, 200,000 raw lines and
4,096 UTF-8 bytes per line. The reader validates UTF-8 across bounded chunk
boundaries and rejects nonfinite decimal input to native applications.
Decimal exponent/scale is bounded by 1,000. Sample counts are at most 1,000,000;
native median total work across **the entire requested grid** is at most
1,000,000 observations. Odd blocks are in `1..255`; seed vectors have at most
255 words. Native plans can reject insufficient range-based precision or
possible overflow before acquiring entropy.

Parse/option errors exit 2; input/preflight errors exit 1. Successful output
uses stdout without stderr diagnostics. Numerical plans and statistical
assumptions are described in [DESIGN.md](DESIGN.md) and
[SEED_SOURCES.md](SEED_SOURCES.md).
