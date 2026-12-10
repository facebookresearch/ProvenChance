<!-- # (c) Meta Platforms, Inc. and affiliates. -->
# CountSketch for signed streams

`Stochastic.CountSketch` supports exact integer updates, including deletions.
Import `Stochastic.Sketch.CountSketchSource` or `ProvenChance`. Keys are
`Fin (2^32)`; an update is `Key × Int`. Width is `2^b`, with `b < 32` for the
statistical laws. Each row caches four GF(2^32) coefficients decoded from two
full 64-bit words and stores arbitrary-precision signed integer counters.

`build` constructs a row. `Row.empty`, `Row.push` and `Row.run` support online
updates. `initializeRows`, `pushRows` and `runRows` operate on all rows, and
`streaming_eq_buildRows` proves their keys and counters equal the batch
implementation. `medianQuery half` computes the integer median of `2*half+1`
row estimates with the shared merge-sort implementation.

One binary-field polynomial jointly supplies the bucket and sign. The low
bit determines a sign (`0` gives `+1`); the next `b` bits choose the bucket.
The exact joint uniform law is proved from the executed hash family. The
analysis uses at most four distinct key sites and does not claim full
independence of all hash values.

For a fixed stream with net frequencies `f` and a fixed query `q`, define the
off-query energy `E = sum_{i != q} f(i)^2`. Repeated keys and cancellations are
grouped before applying the moment laws.

| Property | Certified statement |
| --- | --- |
| Execution | The actual integer query equals `f(q)` plus the proved signed collision sum |
| Unbiasedness | The mean query is exactly `f(q)` under the uniform complete two-word law |
| Exact variance | The error variance is `E / 2^b` |
| One-row tail | At positive threshold `t`, absolute-error probability is at most `E / (2^b*t^2)` |
| Median | If that one-row bound is at most `1/4`, `r = 2*half+1` independent rows have failure probability at most `(8/9)^r` |
| Other sources | The median and streaming theorems transfer through a complete `LawApproximation`, giving `min 1 (scale*bound + slack)` |

The data, updates and query are fixed independently of the source. Independent
row blocks follow from the full joint source-word law. Adaptive queries require
a separate security analysis.

The exact fixtures use positive and negative weights, zero updates, repeated
keys and deletions. Their off-query energy is 103, variance is 103/8, and an
executed three-row median returns the true query frequency 3 for the recorded
source. A separate polynomial-convolution implementation supplies four signed
histograms and ten queries per histogram. Compiled runtime checks cover these
references, streaming/batch equality, integer medians, empty streams and
counters beyond 64 bits.
