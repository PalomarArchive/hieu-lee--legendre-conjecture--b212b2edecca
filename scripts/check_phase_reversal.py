"""Measure the predicted sign changes of F on the pinned Odlyzko table.

Run with the same archive as check_one_sided_zeros.py. This is a floating-point
diagnostic. Neither a grid in t nor any unlisted zeros enter the calculation.
"""
import math

import numpy as np

from check_one_sided_zeros import load_ordinates


def measure(zeros, prefix, n, k):
    x = n * n + n + 0.5
    scale = n + 2
    length = math.sqrt(n)
    left = scale / 2
    width = length * scale
    shift = k * math.tau * x
    if left + width + shift >= zeros[-1]:
        return None

    # Work in V = tT. Split both step functions at every jump of either one.
    def jumps(origin):
        offset = zeros - origin
        return offset[(0 < offset) & (offset < width)]

    edges = np.unique(np.concatenate(([0, width], jumps(left), jumps(left + shift))))
    midpoints = (edges[:-1] + edges[1:]) / 2
    weights = np.diff(edges) / width

    def samples(origin):
        count = np.searchsorted(zeros, origin + midpoints, side="right")
        return 1 - 2 * prefix[count] / scale

    f = samples(left)
    g = samples(left + shift)
    parity = (-1) ** k
    return (float(weights @ f), float(weights @ g),
            math.sqrt(weights @ (g - parity * f) ** 2),
            math.sqrt(weights @ (g + parity * f) ** 2))


if __name__ == "__main__":
    table = load_ordinates()
    print(" n  k    mean F   shifted    RMS error   RMS with opposite sign")
    agree = total = 0
    for anchor in range(32, 108):
        center = anchor ** 2 + anchor + 0.5
        partial = np.r_[0., np.cumsum(np.cos(table * math.log(center)))]
        for multiple in (1, 2, 3):
            result = measure(table, partial, anchor, multiple)
            if result is None:
                break
            a, b, error, opposite = result
            agree += int(error < opposite)
            total += 1
            if anchor in (32, 60, 100):
                print(f"{anchor:3} {multiple} {a:9.6f} {b:9.6f} {error:12.6f} {opposite:12.6f}")
    print(f"Predicted sign has smaller RMS error in {agree}/{total} windows")
