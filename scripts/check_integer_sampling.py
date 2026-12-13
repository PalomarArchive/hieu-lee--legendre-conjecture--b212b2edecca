"""Compare finite zero samples with exact prime powers on the pinned zero table.

Usage: python3 scripts/check_integer_sampling.py database_odlyzko_zeta-20061209.tar.bz2
This uses floating-point arithmetic and the critical-line specialization.
"""
import math
import sys

import numpy as np

from check_one_sided_zeros import load_ordinates


def weight(t):
    """Survival probability for the sum of four independent U[0,1] variables."""
    y = np.clip(4 - t, 0, 4)
    z = np.minimum(y, 4 - y)
    extra = np.maximum(z - 1, 0)
    tail = ((z * z)**2 - 4 * (extra * extra)**2) / 24
    return np.where(y < 2, tail, 1 - tail)


def sample(zeros, m):
    # Convolve the indicator of [-pi, pi] with four boxes of half-width pi/8.
    scale = math.pi * m
    lo, hi = np.searchsorted(zeros, [scale / 2, 1.5 * scale])
    if hi == len(zeros):
        raise ValueError("Sample exceeds the zero table")
    terms = np.cos(zeros[:hi] * math.log(m))
    terms[lo:] *= weight(4 * zeros[lo:hi] / scale - 2)
    return 1 - 2 * terms.sum() / math.sqrt(m)


def prime_exponents(limit):
    """Zero off prime powers, one at primes and r at each proper power p^r."""
    exponents = [0] * (limit + 1)
    composite = bytearray(limit + 1)
    for p in range(2, limit + 1):
        if composite[p]:
            continue
        for j in range(p * p, limit + 1, p):
            composite[j] = 1
        power, r = p, 1
        while power <= limit:
            exponents[power] = r
            power *= p
            r += 1
    return exponents


if __name__ == "__main__":
    table = load_ordinates()
    last = math.floor(table[-1] / (1.5 * math.pi))
    expected = prime_exponents(last)
    worst = (0., 0)
    worst_large = (0., 0)
    failures = []
    for m in range(2, last + 1):
        ratio = sample(table, m) / math.log(m)
        r = expected[m]
        error = abs(ratio - (1 / r if r else 0))
        worst = max(worst, (error, m))
        if m >= 100:
            worst_large = max(worst_large, (error, m))
        if (ratio > 0.75) != (r == 1):
            failures.append(m)
    print(f"m=2..{last}, maximum normalized error {worst[0]:.9g} at m={worst[1]}")
    print(f"m=100..{last}, maximum normalized error {worst_large[0]:.9g} at m={worst_large[1]}")
    print(f"{len(failures)} classification errors, first ten {failures[:10]}")
    sys.exit(bool(failures))
