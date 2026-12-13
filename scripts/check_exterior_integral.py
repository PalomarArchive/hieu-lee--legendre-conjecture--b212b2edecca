#!/usr/bin/env python3
"""Rational enclosure of the one-sided exterior integral in docs/21-pointwise-average.md."""

from fractions import Fraction as F
from math import factorial


def arctan_bounds(q: int) -> tuple[F, F]:
    """Alternating sums for atan(1/q), with 32 and 33 terms."""
    lower = sum(F((-1)**j, (2*j + 1) * q**(2*j + 1)) for j in range(32))
    return lower, lower + F(1, 65 * q**65)


def integral_bounds() -> tuple[F, F]:
    a, b = arctan_bounds(5)
    c, d = arctan_bounds(239)
    # Machin's identity. Round pi^2 outwards once to keep powers inexpensive.
    scale = 10**40
    left = F(((16*a - 4*d)**2 * scale) // 1, scale)
    right = F(((16*b - 4*c)**2 * scale) // 1 + 1, scale)
    if not 9 < left < right < 10:
        raise ArithmeticError("invalid pi-squared enclosure")
    lo = hi = F(-1, 2)
    # Cin(4*pi)/(4*pi^2) + Si(2*pi)/pi. In each series, the term of
    # degree 60 in pi^2 is positive and bounds the remainder after degree 59.
    for j in range(61):
        cin = F(16**(j+1), 4 * (2*j + 2) * factorial(2*j + 2))
        si = F(2 * 4**j, (2*j + 1) * factorial(2*j + 1))
        low_term = (cin + si) * left**j
        high_term = (cin + si) * right**j
        if j % 2:
            lo -= high_term
            hi -= low_term
        else:
            if j < 60:
                lo += low_term
            hi += high_term
    return lo, hi


def main() -> None:
    lo, hi = integral_bounds()
    if not F('0.03029923979810696') < lo < hi < F('0.03029923979810698'):
        raise ArithmeticError("exterior integral enclosure failed")
    print("0.03029923979810696 < I < 0.03029923979810698")
    for density, cap in ((F(4), '0.621197'), (F(36, 11), '0.599162')):
        if F(1, 2) + density * hi >= F(cap):
            raise ArithmeticError(f"cap failed for density {density}")
        print(f"1/2 + ({density}) I < {cap}")


if __name__ == "__main__":
    main()
