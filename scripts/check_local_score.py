#!/usr/bin/env python3
"""Certify the linear prime score for 1 ≤ n ≤ 8192 and every radius H ≥ 1.

The inequalities in docs/21-pointwise-average.md use integer arithmetic only.
No prime data files are required.
"""

from math import isqrt

LIMIT = 8192
SCALE = 10**8


def sieve(limit: int) -> bytearray:
    prime = bytearray([1]) * (limit + 1)
    prime[0:2] = b'\x00\x00'
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p*p::p] = bytes((limit - p*p)//p + 1)
    return prime


def score_lower(n: int, prime: bytearray) -> int:
    """Return a lower bound in units of 1/SCALE."""
    center = 2*n*n + 2*n + 1
    q = 2*n
    q2 = q*q
    start = max(2, (center - 4*q + 1)//2)
    stop = (center + 4*q)//2 + 1
    if stop > len(prime):
        raise ValueError("prime table ends inside the window")
    total = 0
    p = prime.find(b'\x01', start, stop)
    while p != -1:
        m = abs(2*p - center)
        m2 = m*m
        if m < q:
            total += 2*SCALE*q2*min(m, q-m)**2 // (5*m2*(q2-m2))
        else:
            # A floor of a negative quotient rounds outwards.
            total += max(-SCALE*(m-q)*q2 // (m2*(m+q)),
                         -SCALE*q2*q2 // (9*m2*(m2-q2)))
        p = prime.find(b'\x01', p+1, stop)
    # Beyond radius four include every integer, on both sides.
    return total + (-8*SCALE*(3 + 4*n)) // (27*768)


if __name__ == '__main__':
    flags = sieve(LIMIT**2 + 5*LIMIT)
    value, anchor = min((score_lower(n, flags), n) for n in range(1, LIMIT+1))
    if value <= 0:
        raise SystemExit(f"certificate failed at n={anchor}, lower bound {value}/{SCALE}")
    print(f"1 <= n <= {LIMIT}, H >= 1: score >= {value}/{SCALE}; "
          f"smallest certified lower bound at n={anchor}")
