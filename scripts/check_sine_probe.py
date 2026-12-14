"""Scan the sine-weighted zero sum at beta = 5*pi/6 on pinned Odlyzko data.

Usage: python3 scripts/check_sine_probe.py database_odlyzko_zeta-20061209.tar.bz2
Requires Python 3.11+ and NumPy. The calculation uses tabulated ordinates.
"""
import argparse
import hashlib
import math
from pathlib import Path
import tarfile

import numpy as np


ARCHIVE_SHA256 = "8919f01992718b9bf5c0602dbf16dd9d6f58b141b25f67f5cfd59f6cd0f9a0d4"
BETA = 5 * math.pi / 6
LEVEL = 1 / 12
DENSE_LAST = 8192
SPARSE = (16_384, 32_768, 65_536, 131_072, 262_144, 400_000)


def load_ordinates(archive):
    with archive.open("rb") as source:
        if hashlib.file_digest(source, "sha256").hexdigest() != ARCHIVE_SHA256:
            raise ValueError("Expected the pinned SageMath 20061209 archive (SHA-256 mismatch)")
        source.seek(0)
        with tarfile.open(fileobj=source, mode="r:bz2") as table:
            with table.extractfile("database_odlyzko_zeta-20061209/zeros6") as stream:
                zeros = np.loadtxt(stream)
    if (zeros.shape != (2_001_052,) or zeros[0] <= 0
            or not np.all(np.isfinite(zeros)) or not np.all(zeros[1:] > zeros[:-1])):
        raise ValueError("Expected 2,001,052 strictly increasing positive finite ordinates")
    return zeros


def cutoff_index(zeros, height):
    if not 0 < height < zeros[-1]:
        raise ValueError("Cutoff must be positive and strictly below the final tabulated ordinate")
    return zeros.searchsorted(height, side="right")


def sine_sum(zeros, n):
    if n < 1:
        raise ValueError("The square index n must be positive")
    scale = n + 2
    cutoff = BETA * scale
    ordinates = zeros[:cutoff_index(zeros, cutoff)]
    terms = np.cos(ordinates * math.log(n * n + n + 0.5))
    terms *= np.sin((cutoff - ordinates) / scale)
    return float(terms.sum() / scale)


def integrate_cutoffs(zeros, n):
    """Integrate the step function of cosine sums against cos(beta - t)."""
    scale = n + 2
    beta = 5 * np.arccos(np.longdouble(-1)) / 6
    cutoff = beta * scale
    ordinates = zeros[:cutoff_index(zeros, cutoff)]
    if ordinates.size == 0:
        return 0.0
    phase = np.log(np.longdouble(n * n + n + 0.5))
    cumulative = np.multiply(ordinates, phase, dtype=np.longdouble)
    np.cos(cumulative, out=cumulative)
    np.cumsum(cumulative, out=cumulative)
    half_width = np.empty_like(cumulative)
    np.subtract(ordinates[1:], ordinates[:-1], out=half_width[:-1])
    half_width[-1] = cutoff - ordinates[-1]
    half_width /= 2 * scale
    # The cosine integral on a step uses the sine difference at its endpoints.
    midpoint_phase = np.subtract(cutoff, ordinates, dtype=np.longdouble)
    midpoint_phase /= scale
    midpoint_phase -= half_width
    np.cos(midpoint_phase, out=midpoint_phase)
    np.sin(half_width, out=half_width)
    cumulative *= midpoint_phase
    cumulative *= half_width
    return 2 * cumulative.sum() / scale


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("archive", type=Path)
    args = parser.parse_args()
    try:
        zeros = load_ordinates(args.archive)
        last_cutoff = BETA * (SPARSE[-1] + 2)
        last_count = cutoff_index(zeros, last_cutoff)
    except (OSError, ValueError) as error:
        parser.error(str(error))

    anchors = (*range(1, DENSE_LAST + 1), *SPARSE)
    scores = {n: sine_sum(zeros, n) for n in anchors}
    high = max(scores, key=scores.__getitem__)
    absolute = max(scores, key=lambda n: abs(scores[n]))
    checks = tuple(sorted({1, 4, 64, DENSE_LAST, SPARSE[-1], high, absolute}))
    error = max(abs(scores[n] - integrate_cutoffs(zeros, n)) for n in checks)
    if not error < 1e-10:
        raise ArithmeticError(f"Direct sum and cutoff integral differ by {error:.3g}")

    crossings = [n for n in anchors if scores[n] >= LEVEL]
    print("Finite scan at beta = 5*pi/6")
    print(f"{len(zeros):,} tabulated ordinates through {zeros[-1]:.9f}, "
          f"largest cutoff {last_cutoff:.9f} includes {last_count:,}")
    print(f"{len(anchors):,} anchors, n=1..{DENSE_LAST} and {len(SPARSE)} larger samples")
    print("Larger samples (n, S) " + ", ".join(f"({n}, {scores[n]:+.12f})" for n in SPARSE))
    print(f"Maximum S={scores[high]:+.12f} at n={high}")
    print(f"Maximum |S|={abs(scores[absolute]):.12f} at n={absolute} "
          f"(S={scores[absolute]:+.12f})")
    print(f"{len(crossings):,} sampled anchors with S >= 1/12 ({LEVEL:.12f})")
    if crossings:
        print(f"First {min(10, len(crossings))} such anchors {crossings[:10]}, "
              f"last at n={crossings[-1]}")
    print(f"S(1)={scores[1]:.12f}")
    print(f"Independent cutoff integral at n={checks} agrees within {error:.3g}")
    print("Asymptotically under RH, the harmonic sieve gives S >= 1/12 - epsilon "
          "on sufficiently large empty square intervals for each fixed epsilon > 0.")


if __name__ == "__main__":
    main()
