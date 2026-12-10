<!-- # (c) Meta Platforms, Inc. and affiliates. -->
# Contributing

Use the pinned Lean **4.36.0** toolchain and dependency manifest. For routine
changes run `python3 scripts/check.py --quick`. It builds with warnings as
errors, audits axioms, checks source/dependency coverage, and runs native and
independent CLI regressions. Documentation-only edits do not invalidate the
logical source fingerprint. They still need link and factual review.

The project license is CC BY-NC 4.0 (see LICENSE); contributions are accepted
under the same license. Code adapted from Apache-2.0 sources keeps its upstream
license and notice.

The full `python3 scripts/check.py` gate is for CI and release preparation.
It independently checks every project logical declaration, including private
helpers and tooling, with nanoda and Lean. Do not weaken the three-axiom policy,
change the checker pins to avoid a failure, or silently replace a contract
baseline. Diagnose checker discrepancies and retain a reproducible report.

`scripts/contracts.json` preserves 26 headline theorem types and their reachable
project definitions from the supplied review. `contracts-v0.4.json` protects the
new implementation contracts. Proof bodies may change while these interfaces
and models remain fixed. A deliberate statement/model change needs an explicit
baseline change and mathematical review; a baseline freeze alone does not
constitute external review.

Add verification appropriate to the mathematical or executable change. Native
Float tests must use an independent model and meaningful boundary cases, not a
copy of the implementation. State joint independence, source selection,
measurability, integrability, failure and finite-horizon assumptions precisely.
A theorem for successful outputs is not a bound on failure. A PRF advantage is
not a total-variation bound without the appropriate statistical premise.

Generate API pages with `python3 scripts/docs.py`. Generated `docs/*.json`,
platform records and API output are release/CI artifacts and are ignored by Git.
The source archive is built by `scripts/release.py` only after matching native
macOS and clean Ubuntu evidence. Private review inputs and agent state stay
outside commits and distributions.

## Pull Requests
We actively welcome your pull requests.

1. Fork the repo and create your branch from `main`.
2. If you've added code that should be tested, add tests.
3. If you've changed APIs, update the documentation.
4. Ensure the test suite passes.
5. Make sure your code lints.
6. If you haven't already, complete the Contributor License Agreement ("CLA").

## Contributor License Agreement ("CLA")
In order to accept your pull request, we need you to submit a CLA. You only need
to do this once to work on any of Meta's open source projects.

Complete your CLA here: <https://code.facebook.com/cla>

## Issues
We use GitHub issues to track public bugs. Please ensure your description is
clear and has sufficient instructions to be able to reproduce the issue.

Meta has a [bounty program](https://bugbounty.meta.com/) for the safe
disclosure of security bugs. In those cases, please go through the process
outlined on that page and do not file a public issue.

## Coding Style
- Run `python3 scripts/check.py --quick` before opening a pull request. It is
  the project's lint and test gate: Lean warnings are errors, and the source and
  axiom audits enforce the rules below.
- Outside comments and strings, Lean code must not use `sorry`, `admit`,
  `axiom`, `native_decide`, `ofReduceBool`, `unsafe`, `partial`,
  `implemented_by` or `extern`. Proofs may depend only on the axioms `propext`,
  `Classical.choice` and `Quot.sound`.
- Lean builds with `autoImplicit = false` and `warningAsError = true`: declare
  every variable explicitly and leave no warnings.
- Import every new Lean module, directly or transitively, from a library root
  (`ProvenChance`, `StochasticTests`, `StochasticTools.Export`, `Main` or
  `RuntimeTests`). The source audit rejects modules that the axiom audit cannot
  reach.
- Keep the Lean 4.36.0 toolchain and the pinned Mathlib, FloatLib and PolyFun
  revisions, and lock every dependency to a commit.
- Python scripts are validation and release tooling. The library and CLI must
  not depend on Python at runtime.
