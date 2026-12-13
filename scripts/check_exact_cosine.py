"""Test the exact filter identity with a finite zero table, without claiming a tail bound."""
import math

import numpy as np
from scipy.special import roots_legendre
from sympy import factorint

from check_one_sided_zeros import load_ordinates


def harmonic(r):
    return np.sinc(r) ** 2


def isolated(r):
    scale = 1.5 * math.pi
    return (1 + np.sinc(r) + scale * np.sinc(1.5 * r)) / (2 + scale)


def check(n, zeros, notch):
    x = n * (n + 1) + 0.5
    w = math.log((n + 1) ** 2 / x)

    def offset(m):
        return math.log(m / x) / w

    primes, powers = [], []
    for m in range(n ** 2 + 1, (n + 1) ** 2):
        factors = factorint(m)
        if len(factors) == 1:
            (primes if m in factors else powers).append(m)

    def multiplier(t):
        z = np.abs(t)
        value = np.where(z <= 0.5, 1 - 1.5 * z, (1 - z) ** 2 / (2 * z)) * np.sinc(t / np.pi)
        for j in powers:
            value *= notch(t / offset(j))
        return value

    prime_mass = math.fsum(math.log(p) / math.sqrt(p) * multiplier(offset(p)) for p in primes)
    assert prime_mass > 0
    assert all(abs(multiplier(offset(j))) < 1e-12 for j in powers)

    # Check the sample recurrence independently of the zero-table truncation.
    angles = np.array([offset(p) for p in primes])
    mass = np.array([math.log(p) / math.sqrt(p) for p in primes]) * multiplier(angles)
    samples = np.sin(np.outer(np.arange(4 * n), angles)) @ (mass / np.sin(angles))
    nodes = np.cos(angles)
    for k in range(4 * n - 1):
        assert abs(samples[1] - mass @ (nodes ** k)) < 1e-11
        samples = np.r_[0.0, (samples[:-2] + samples[2:]) / 2]

    def spectral(order):
        # Split at the change of formula for Q. The factor four counts both signs of v and γ.
        nodes, weights = roots_legendre(order)
        z = np.concatenate(((nodes + 1) / 4, (nodes + 3) / 4))
        coeff = np.tile(weights / 4, 2) * multiplier(z) * w

        def pole(s):
            return np.exp(s / 2) - np.exp(-s / 2) / np.expm1(2 * s)

        main = coeff @ (pole(math.log(x) + w * z) + pole(math.log(x) - w * z))
        pieces = []
        for i in range(0, len(zeros), 250):
            g = zeros[i:i + 250]
            pieces.append(4 * np.cos(g * math.log(x)) * (np.cos(np.outer(g, w * z)) @ coeff))
        return main - np.cumsum(np.concatenate(pieces))

    # Increase quadrature order with the largest phase and verify at a second order.
    phase = zeros[-1] * w + sum(2 * math.pi / abs(offset(j)) for j in powers)
    order = round(96 + 0.18 * phase)
    trace = spectral(order)
    assert np.max(np.abs(trace - spectral(order + 60))) < 1e-9
    error = trace[-1] - prime_mass
    print(f"n={n:3} {notch.__name__:8} prime mass {prime_mass:.9g}, "
          f"truncated M-Z {trace[-1]:.9g}, residual {error:+.3g}")
    assert abs(error) < 0.001
    return prime_mass


if __name__ == "__main__":
    ordinates = load_ordinates()[:12000]
    for anchor in (2, 3, 5, 6, 10, 11, 12, 18, 26, 30, 50, 100):
        original = check(anchor, ordinates, harmonic)
        if anchor in (2, 5, 11, 18):
            modified = check(anchor, ordinates, isolated)
            if anchor == 18:
                assert modified > original
