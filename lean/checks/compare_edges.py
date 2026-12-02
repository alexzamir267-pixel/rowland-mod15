"""T-0010: compare the Lean list E(m) (stdin, from checks/Edges.lean) with candidate_edges(m)
of families/window_coverage.py and with the sizes in onestep/check_onestep.py, for every
odd m <= 105. Fails if a modulus is missing, a pair repeats, or the sets differ."""
import os
import re
import sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")
sys.path.insert(0, os.path.join(ROOT, "families"))
sys.path.insert(0, os.path.join(ROOT, "onestep"))
from window_coverage import candidate_edges  # noqa: E402
from check_onestep import EXPECTED  # noqa: E402

seen = {}
for line in sys.stdin.read().splitlines():
    m, _, body = line.partition(":")
    pairs = [tuple(map(int, p)) for p in re.findall(r"(\d+),(\d+)", body)]
    seen[int(m)] = pairs
assert sorted(seen) == list(range(3, 106, 2)), sorted(seen)
total = 0
for m, pairs in seen.items():
    assert len(pairs) == len(set(pairs)), m
    assert set(pairs) == candidate_edges(m), m
    assert len(pairs) == EXPECTED[m][0], m
    total += len(pairs)
print(f"Lean E(m) equals candidate_edges(m) for all odd m <= 105: moduli={len(seen)} edges={total}")
