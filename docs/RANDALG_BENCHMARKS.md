<!-- # (c) Meta Platforms, Inc. and affiliates. -->
# RandAlgBench

Eight proof tasks pair identical exported theorem types with automated and manual proofs. All 16 proofs belong to the public independently certified ownership roots. The benchmark measures elaboration of temporary instrumented copies; the certified source contains no instrumentation.

The current macOS measurements use five fresh Lean 4.36.0 processes, one thread each. Heartbeats measure Lean elaboration work; they do not measure the running algorithm or imply a general speedup. The manual variants use fewer heartbeats on 7 of the eight tasks. These small tasks do not measure arbitrary-scale tactic performance.

| Task | Automated median heartbeats | Manual median heartbeats | Exported types |
| --- | ---: | ---: | --- |
| discrete measurability | 41 | 20 | Identical |
| nonlinear drift measurability | 494 | 183 | Identical |
| finite integrability | 165 | 68 | Identical |
| finite prefix freshness | 301 | 108 | Identical |
| assembled freshness | 348 | 265 | Identical |
| symbolic prefix freshness | 163 | 87 | Identical |
| conditional prefix | 177 | 95 | Identical |
| three coin probability | 331 | 1413 | Identical |

The proof tasks cover discrete and nonlinear measurability, finite-program integrability, finite and symbolic coordinate footprints, assembled freshness, derived conditional distributions, and an actual three-draw program law. The suite uses project-authored statements.

Reproduce after a library certificate has generated its export:

```sh
python3 scripts/randalg_bench.py --export .lake/certification/library-and-proof-tests.ndjson --output .lake/randalgbench-fresh.json
```

The runner checks both canonical exported theorem types, the source and export hashes, the Lean executable hash, all 16 counts in every process, and the unchanged project source fingerprint. It refuses to overwrite measurements. [Raw measurements](RANDALG_BENCHMARKS.json) retain every transcript and source binding.

Historical scoped certificate: six moment/benchmark roots, 248 owned declarations, 31,250 closure declarations; both Nano 0.4.33 and Lean 4.36 paranoid checking, both provenance graphs, and four actual false-claim controls passed.
