<!-- # (c) Meta Platforms, Inc. and affiliates. -->
# Benchmarks

Run `python3 scripts/bench.py` after building. The source-bound generated
`BENCHMARKS.json` records platform and **12 workloads**, each with one warmup
and three measured deterministic replays. Results are checked against
independent Fraction/IEEE/modular models. Compilation is excluded; each recorded
scope says whether startup, input preflight, setup and guards are included.

| Workloads | Purpose |
| --- | --- |
| Diagnostic mean/SGD × Float/rational/certified (6) | Existing exact-shadow comparison paths, 10,000/100,000 samples |
| Native library median and Gaussian (2) | Sustained 410,000-observation median and 10,000-step guarded Gaussian fixture |
| Native CLI median, 41×4,096 and 129×2,048 (2) | Actual no-sampled-shadow application including conversion/preflight/reporting |
| Native CLI Freivalds, dimension 64 (1) | Three cached matrix-vector products, input and modular report |
| Native CLI categorical, 1,000 draws (1) | Exact normalized stored binary64 weights, retained fair-bit buffer and complete report |

Native performance regressions caught two Lean compilation issues: nested
`Fin.cons` lookup evaluated an unused recursive result, and an eta-expanded
helper rebuilt its cached array at each lookup. A proved compiler simplification also repairs generic Fin.cons-based IID vectors while preserving their frozen logical definitions. Direct finite-index selection
and explicit arrays in the fully applied matrix checker fix the executions.
`FieldSeeds.cons_eq` and `Freivalds.check_eq` prove the optimized functions equal
their original mathematical descriptions. Integration tests retain large block
and matrix cases so a slowdown cannot hide behind tiny fixtures.

Wall times are empirical observations, not complexity certificates or SLAs.
Input preflight reads all data; median sampling does not establish a one-pass,
constant-memory streaming estimator. Freivalds avoids full matrix multiplication
in its native checker. Separate native macOS and Ubuntu records identify the
actual measured architecture. Old records do not describe changed source.
