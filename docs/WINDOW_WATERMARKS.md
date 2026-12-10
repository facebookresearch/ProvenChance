<!-- # (c) Meta Platforms, Inc. and affiliates. -->
# Bounded-cache watermark generation

`Stochastic.Watermark.Window` executes a finite token history using a complete
polynomial key and a bounded recent-context cache. `prepare` checks the source,
address, query and cache budgets before the byte reader runs. `Plan.generate`
and `Plan.fromSource` use the same token-generation definition; the source
entry point requests exactly `8 * plan.words` bytes once and preserves malformed
lengths and reader exceptions.

Contexts are `Fin C`, supplied by the caller's history-to-context function.
The token kernel receives the emitted history and a 32-bit field word. Context
addresses occupy the first `C` field elements; globally fresh time addresses
occupy the next `plan.horizon` elements. The checked address bound prevents
aliasing between these blocks. The horizon is at most twice the number of
complete 64-bit coefficient words, and the allocator admits at most 4,096 such
words and an 8,192-context cache.

`Plan.cache_bound` proves the actual interpreter retains at most
`plan.window` contexts for every source vector. The audit state records older
contexts for analysis; `run_live` proves erasing that audit state gives the
actual bounded-cache interpreter. The audit's all-seen set and escape flag are erased from runtime state.

`Plan.model_bound` and `Plan.model_tv` prove the complete token-history law
differs from the independently sampled finite-word kernel model by at most
the probability that a previously seen context recurs after it has left the
cache. Fresh adaptive-query laws are derived from the polynomial's complete
coefficient law and query budget. This is a bound on the entire output event;
it does not multiply the error by the vocabulary cardinality.

`Plan.full_window_law` proves exact equality with that model when the cache
covers the whole horizon. `Plan.total_model_tv` adds a separately proved kernel
error once to the escape probability. Its reference law is the complete
uniform coefficient ensemble; a physical reader needs its own whole-source
law contract. This API does not supply a floating Gumbel-to-softmax theorem or
independence between documents reusing one fixed key.

The public scope contains 19 ownership roots and 416 independently checked
logical declarations. Both pinned kernels, both provenance graphs, all three
compiled module parts, complete private ownership, four genuine false-claim
controls and offline replay passed. The native suite checks 612 exact
polynomial-field/history/cache traces, nine profile/reader failures and the
zero-byte source case. The standalone
[`watermark_window_reference.py`](../scripts/watermark_window_reference.py)
reproduces the frozen fixture bytes and performs 35 exhaustive small-oracle
escape/total-variation comparisons.

The 682-module public checkpoint also passed both kernels, all 63 native groups
and offline replay of all three complete exports.
