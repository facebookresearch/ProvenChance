<!-- # (c) Meta Platforms, Inc. and affiliates. -->
# Pixel smoothing certificates and shared-key testing

`Stochastic.PixelSmoothing.fromPixelsSource` runs randomized smoothing for any
deterministic classifier on eight-bit pixels. Image coordinates become exact
integer centers. Gaussian perturbations are centered before binary64 rounding;
the classifier then applies the specified nearest-integer half-up
quantization and clamps each coordinate to the range zero through 255.
All 256 pixel values are proved to survive the identity conversion.

The algorithm selects its candidate class with an independent pilot and uses
fresh confidence trials for that selected class. Exact rational
Clopper–Pearson bounds feed the Gaussian radius gate. The gate incorporates
the proved numerical sampler defect and returns an optional class/radius
certificate. Validation of scale, confidence parameters, fuel and resource
limits completes before the first entropy read. `fromPixelsSystem` supplies
the system byte reader.

`words_false_certificate` bounds the probability of returning a certificate
whose class changes at some real Euclidean perturbation inside its radius.
The bound holds for every deterministic pixel classifier and uses the actual
returned class/radius pair. It does not need a class-count union bound or
charge the pilot's sampler defect as a confidence failure. Abstention remains
an ordinary result. `source_false_certificate` transfers the complete event
through a declared law for the whole entropy vector, with the source defect
charged once. The returned radius is the conservative Gaussian majority radius.
This is a fixed-radius test at caller-supplied `σ·t`, accepted by a verified CDF
enclosure and confidence gate. It does not implement the adaptive radius
`σ·Φ⁻¹(p_lower)`.

The native suite contains 27 independently generated reports: six certificates
and 21 abstentions. It checks quantization boundaries, all 256 identity values,
returned confidence endpoints and radii, exact entropy positions, rejected
profiles and reader errors. These fixtures are reproducible with
`python3 scripts/native_references.py`.

Watermark tests that share one key require a joint statement. The
`Stochastic.Watermark.MultipleDocuments` import provides a familywise
false-positive bound for a fixed finite document family. Each document can use
its own length, detector plan and significance level. The bound sums those
levels and requires no independence between documents. The source version
transfers the complete family event and charges one defect for the shared key.

`Stochastic.WatermarkDocumentRate.key_probability` instead bounds the
probability, over the key law, that the fraction flagged in a specified finite
document family exceeds a threshold. This states precisely how a key-level
guarantee relates to a conditional false-positive fraction. A separate certified
finite p-value example shows that calibration under a random key does not
imply calibration for every fixed key. An analysis of randomly drawn real
documents must also specify their document law.

The adaptive oracle reduction supplies another precise boundary.
`Stochastic.Randomness.AdaptivePRFTransfer` constructs a Boolean distinguisher
for the actual stored-Float rounding program and preserves its adaptive query
trace and budget. Any proved ideal random-function bound transfers with that
test's explicit oracle advantage. A security claim for a concrete PRF needs a
justified bound on the advantage of that implementation. The library also
retains its exact counter-generator distinguisher as a negative control.

See [pixel quantization](../Stochastic/Statistics/Pixel/Domain.lean),
[returned-certificate theorems](../Stochastic/Statistics/Pixel/Smoothing.lean),
[shared-key familywise bounds](../Stochastic/Watermark/MultipleDocuments/Basic.lean),
[conditional document-rate bound](../Stochastic/Watermark/MultipleDocuments/ConditionalRate.lean)
and [adaptive oracle reduction](../Stochastic/Randomness/AdaptivePRFTransfer.lean).
