<!-- # (c) Meta Platforms, Inc. and affiliates. -->
# Count-Min frequency estimation

`Stochastic.CountMin` maintains exact nonnegative integer frequencies in
power-of-two bucket arrays. Import `Stochastic.Sketch.CountMinSource` or
`ProvenChance`. Keys are `Fin (2^32)`; updates are `Key × Nat`, including repeated
keys and zero weights. Counters use arbitrary-precision `Nat`.

For width `2^b`, `build b words entries` constructs a cached row from one full
64-bit source word. `Row.empty`, `Row.push` and `Row.run` support streaming
updates. `initializeRows`, `pushRows` and `runRows` stream all rows; the theorem
`streaming_eq_buildRows` identifies their actual arrays and keys with the batch
implementation. `minimumQuery` takes the minimum estimate across a nonempty
vector of rows.

Each row decodes its source word through the actual SplitMix64 permutation
and evaluates an affine polynomial over the proved binary field GF(2^32).
Selected hash bits determine a bucket. For `b ≤ 32`, the library proves the
exact uniform bucket law and pairwise independence for distinct keys.

| Property | Certified statement |
| --- | --- |
| Deterministic accuracy | `frequency key entries ≤ query (build b words entries) key` for every source; the replicated minimum also cannot underestimate |
| Mean collision error | `(mass entries - frequency key entries) / 2^b` under the uniform complete-word law |
| One-row tail | At positive threshold `t`, overestimation probability is at most `(mass - frequency)/(2^b*t)` |
| Replicated minimum | For `r > 0` independent row words, the tail is at most `((mass - frequency)/(2^b*t))^r` |
| Other source laws | `source_minimum_error` and its streaming version transfer the bound through `LawApproximation`, yielding `min 1 (scale*bound + slack)` |

The stream and query key are fixed independently of the source. Row
independence follows from the full joint source-word law; pairwise hash values
within a row do not provide adaptive-query security. Repeated stream
occurrences are combined through their integer weights in the proof.

The public fixtures include collisions, repeated keys, zero weights and an
exact mean-noise calculation. A separate polynomial-convolution implementation
supplies reference arrays and queries for four source keys. Ahead-of-time
runtime checks exercise these references, streaming/batch equality, replicated
minima, width one and counters exceeding 64 bits.
