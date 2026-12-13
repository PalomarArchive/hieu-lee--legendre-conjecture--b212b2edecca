"""Check the one-sided cosine threshold numerically beyond the Lean prefix.

Run with Python 3.11+, NumPy, and the SageMath database_odlyzko_zeta-20061209
archive as the sole argument. No network access is used.
"""
import hashlib
import math
from pathlib import Path
import sys
import tarfile

import numpy as np


def load_ordinates():
    if len(sys.argv) != 2:
        raise SystemExit(f"Usage: {sys.argv[0]} database_odlyzko_zeta-20061209.tar.bz2")
    archive = Path(sys.argv[1])
    with archive.open("rb") as source:
        digest = hashlib.file_digest(source, "sha256").hexdigest()
    if digest != "8919f01992718b9bf5c0602dbf16dd9d6f58b141b25f67f5cfd59f6cd0f9a0d4":
        raise ValueError("Expected the SageMath 20061209 archive")
    with tarfile.open(archive, "r:bz2") as table:
        stream = table.extractfile("database_odlyzko_zeta-20061209/zeros6")
        zeros = np.loadtxt(stream, max_rows=100001)
    if zeros.shape != (100001,) or not np.all(np.diff(zeros) > 0):
        raise ValueError("Truncated or unsorted zero table")
    assert zeros[0] == 14.134725142 and zeros[-1] == 74921.929793960
    return zeros


if __name__ == "__main__":
    zeros = load_ordinates()
    last = math.floor(zeros[-1] / math.tau) - 2
    worst = (0.0, 0, 0.0, 0)
    steps = 0
    for n in range(4097, last + 1):
        lo, hi = (n + 2) / 2, math.tau * (n + 2)
        left, right = zeros.searchsorted([lo, hi], side="right")
        assert 0 < left < right < len(zeros)
        center = math.log(n * n + n + 0.5)
        partial = np.cos(zeros[:right] * center).cumsum()
        # Between jumps a positive sum divided by V decreases. Include the left limit
        # of the window and every jump up to and including the last cutoff.
        candidates = partial[left - 1:] / np.maximum(lo, zeros[left - 1:right])
        i = int(candidates.argmax())
        worst = max(worst, (float(candidates[i]), n, max(lo, float(zeros[left - 1 + i])), left + i))
        steps += len(candidates)
    ratio, anchor, V, count = worst
    phase = math.log(anchor * anchor + anchor + 0.5)
    reference = math.fsum(math.cos(g * phase) for g in zeros[:count]) / V
    assert abs(reference - ratio) < 1e-10
    print(f"n=4097..{last}, {steps} candidates, max positive C/V={ratio:.12f} "
          f"at n={anchor}, V={V:.9f}, {count} zeros")
    assert ratio < 0.157
