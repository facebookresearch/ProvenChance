# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Independent carryless-convolution references for binary sketches and block seeds."""
from fractions import Fraction
from reference import next_word, seed_for_word
from sketch_tests import multiply

def coefficients(words):
    result = []
    for seed in words:
        word, _ = next_word(seed)
        result.extend([word >> 32, word & ((1 << 32)-1)])
    return result

def polynomial(values, key):
    power, result = 1, 0
    for value in values:
        result ^= multiply(value, power)
        power = multiply(power, key)
    return result

def block_words(source, rows, width):
    values = coefficients(source)
    result = []
    for row in range(rows):
        words = []
        for word in range(width):
            slot = (row*width+word)*2
            high = polynomial(values, slot)
            low = polynomial(values, slot+1)
            seed = seed_for_word((high << 32) | low)
            if coefficients([seed]) != [high, low]:
                raise RuntimeError("independent block-word inverse failed")
            words.append(seed)
        result.append(words)
    return result

def binary_mean(source_word, data, samples):
    if not data or len(data) & (len(data)-1) or samples <= 0:
        raise ValueError("a mean requires a power-of-two population and positive sample count")
    values = coefficients([source_word])
    return Fraction(sum(data[polynomial(values, key) % len(data)] for key in range(samples)), samples)

def median_means(source, rows, data, samples):
    if rows <= 0 or rows % 2 != 1:
        raise ValueError("median requires a positive odd row count")
    keys = block_words(source, rows, 1)
    means = [binary_mean(key[0], data, samples) for key in keys]
    return keys, means, sorted(means)[rows//2]
