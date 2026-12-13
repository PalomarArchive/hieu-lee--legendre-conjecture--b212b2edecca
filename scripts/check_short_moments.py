#!/usr/bin/env python3
"""Compare short-interval moments with the Legendre threshold and the Gaussian scale.

For a weight a, the block moment is

    M_q(a, X) = sum_{X <= x < 3X} |sum_{x < m <= x+H} a(m) - H|^q,   H = isqrt(X).

docs/22-extra-hypotheses.md proves that an empty square interval (n^2, (n+1)^2) with X = n^2
forces M_q(Lambda, X) >= (n+1)(n - B_n)^q, about X^((q+1)/2). The Gaussian prediction is
X^(1+q/4) (log X)^(q/2). The table reports both ratios for the von Mangoldt function and for
the weight with every interval of power-of-two index deleted. The run is numerical evidence
only. It proves nothing about large X.
"""

from math import isqrt, log

import numpy as np

XS = [10**4, 10**5, 10**6, 10**7]
QS = [2.0, 4.0]


def von_mangoldt(limit: int) -> np.ndarray:
    prime = np.ones(limit + 1, dtype=bool)
    prime[:2] = False
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p * p::p] = False
    lam = np.zeros(limit + 1)
    for p in np.flatnonzero(prime):
        lp = log(int(p))
        q = int(p)
        while q <= limit:
            lam[q] = lp
            if q > limit // int(p):
                break
            q *= int(p)
    return lam


def delete_dyadic(lam: np.ndarray) -> np.ndarray:
    out = lam.copy()
    n = 1
    while n * n < len(out):
        out[n * n + 1:min((n + 1) ** 2, len(out))] = 0.0
        n *= 2
    return out


def block_moment(prefix: np.ndarray, X: int, q: float) -> float:
    H = isqrt(X)
    x = np.arange(X, 3 * X)
    dev = prefix[x + H] - prefix[x] - H
    return float(np.sum(np.abs(dev) ** q))


def main() -> None:
    limit = 3 * XS[-1] + isqrt(XS[-1]) + 1
    lam = von_mangoldt(limit)
    weights = {"Lambda": lam, "deleted": delete_dyadic(lam)}
    # prefix[k] = sum_{m <= k} a(m), so prefix[x+H] - prefix[x] covers x < m <= x+H.
    prefixes = {k: np.cumsum(v) for k, v in weights.items()}
    print(f"{'weight':8} {'q':>3} {'X':>9} {'M/gauss':>10} {'M/threshold':>12}")
    for name, prefix in prefixes.items():
        for q in QS:
            for X in XS:
                M = block_moment(prefix, X, q)
                gauss = X ** (1 + q / 4) * log(X) ** (q / 2)
                threshold = X ** ((q + 1) / 2) / 2 ** q
                print(f"{name:8} {q:3.0f} {X:9d} {M / gauss:10.4f} {M / threshold:12.4f}")


if __name__ == "__main__":
    main()
