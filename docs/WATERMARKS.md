<!-- # (c) Meta Platforms, Inc. and affiliates. -->
# Executed watermark detection

Import `ProvenChance` or `Stochastic.Watermark`. The detector computes a
conservative binary64 p-value from actual 32-bit word scores. Its production
kernel uses a downward 128-bit dyadic logarithm, rational exponential and
integer-Gamma tail enclosures, and upward rounding over the complete binary64
unit grid. It uses no native `Float.log` or `Float.exp`.

A context retains the complete bounded history and current token. Equality
and deduplication compare those values exactly. The token adapter checks the
window and document lengths before constructing histories; each admitted
context is scored once. Repeated input contexts keep their last occurrence.

| Execution profile | Admission rule | Statistical result |
| --- | --- | --- |
| Random-function keyed detector | 1–4,096 distinct contexts | `Plan.executed_calibrated`: false-positive probability at most alpha over the declared random-function key ensemble |
| Fresh independent word reader | Four bytes per retained context; one exact-length read | `Plan.read_calibrated` and `Plan.actual_read_calibrated`: complete reader outcomes, including errors, with all-event source-law transfer |
| Polynomial key | 1–16 complete UInt64 words; positive moment order at most the word count | Actual cached GF(2^32) polynomial evaluation; 2W-wise word laws from the complete seed codec |
| Polynomial document within the tuple budget | Retained count at most 2W | Conservative integer-Gamma calibration |
| Longer polynomial document | Retained count at most 4,096 | Proved even-moment p-value, using the actual score mean bound and independence order |
| Shared registry | Raw registry length at most 32,768; every document context present | Exact stable field identifiers and collision-free lookup across documents |
| Token adapter | Window 0–128; raw token length 1–4,096 | Entire optional result calibrated; rejection occurs before key-byte reads |

`WatermarkPolynomialIndexed.native` chooses its calibration rule from the
retained count and key budget. The polynomial even-moment envelope is explicit:
`2 * (6*m)^m * (N*1024)^m`. This conservative bound can return one for short
documents even with large scores. Its mathematical validity does not imply
high detection power. The slower unbounded-denominator exact-log candidate
is retained in the private research archive and is excluded from the public
production imports.

The refined API, `WatermarkPolynomialIndexed.refinedNative` and `evaluateRefinedTokens`, keeps the
integer-Gamma rule within the 2W-coordinate budget. For longer documents it
chooses the smaller calibrated p-value from the variance bound `32*N` and the
even-moment envelope above. The variance bound uses the actual bounded score
and its mean bound; it improves the generic squared-range estimate. Both
p-values use the same score and are monotone in that score, which permits their
minimum without an added union-bound factor. Complete-grid upward binary64
rounding preserves the calibration theorem. Independent native references
include 29 strict improvements over the earlier moment-only value.
`refinedTokensFromSource` and `Registry.evaluateRefined` retain the token,
source-error and stable-identifier contracts.

Construct one complete-context registry before choosing the key, and share
that registry and key between watermark generation and detection. Every token
adapter now requires the registry; missing contexts are rejected before a key
read. A fresh random key is suitable for a calibration experiment, while
detection of an existing watermark uses its writer's original key.

```lean
import ProvenChance

open Stochastic

def detectTokens (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (tokens : List UInt32) (key : EntropyVector.Words 4) : Option Float :=
  WatermarkPolynomial.evaluateTokens registry 4 tokens 4 4 key

example (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (tokens : List UInt32) (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    (EntropyVector.seedProgram 4).law.toOuterMeasure
      {key | ∃ output,
        WatermarkPolynomial.evaluateTokens registry 4 tokens 4 4 key = some output ∧
          Numeric.IEEE.real output ≤ alpha} ≤ ENNReal.ofReal alpha :=
  WatermarkPolynomial.evaluateTokens_calibrated registry 4 tokens 4 4 alpha h0 h1
```

For fixed-key use across documents, build a `WatermarkRegistry.Registry` from
the corpus contexts independently of the key, then call `registry.planFor`
or `registry.evaluate` on each document plan using the same key vector.
`Registry.lookup_injective` proves that equal identifiers imply equal complete
contexts; `Registry.evaluate_calibrated` includes missing-context rejection.
`Registry.planFor_lookup` proves that the actual identifier at every evaluation
point is the registry lookup of that complete context. The low-level unindexed
`KeyPlan` uses consecutive points for calibration models; it does not provide a
context-key detector. Text detection uses the indexed registry API. Regression
tests use one shared registry and one key to distinguish two same-length token
sequences on both ordinary and refined token paths.

The random-function detector also proves a family-wise union bound for fixed
documents sharing one key, without assuming document independence. The key
ensemble guarantee does not assert that every fixed key has the same realized
false-positive rate. Key-dependent document selection requires the separately
proved adaptive query contract and its distinct-query budget; the fixed-document
calibration theorem cannot be applied to arbitrary adaptive selection.

The repeated-context companion is an actual counterexample: scoring 64 copies
of one keyed context without deduplication has false-positive mass at least
1/8 at threshold 2^-20. The deduplicated detector is calibrated at that same
threshold. This is a statement about the executed bounded-log kernel.

Reader errors and malformed lengths are retained. The polynomial source
contract has type `PMF (Except String ByteArray)` and transfers to the complete
executed decoder, with upper bound
`min 1 (scale * ENNReal.ofReal alpha + slack)`. A physical OS reader does not
acquire a uniform law by calling `IO.getRandomBytes`; the exact reference law
and any quantified actual-source defect remain explicit theorem inputs.

The private random-function family passed both pinned kernels for 498 owned
declarations and offline replay; its actual native run passed 66 groups. The
private polynomial family passed both kernels for 639 owned declarations and
offline replay, and its actual native run passed 162 groups.
