"""T-0011: compare the Lean sets P_2(m) (stdin, from checks/Sharpen.lean) with projected(m, 2)
of families/sharpen_mod3.py for m = 5, 7, 11, 13."""
import os
import re
import sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")
sys.path.insert(0, os.path.join(ROOT, "families"))
from sharpen_mod3 import projected  # noqa: E402

SIZES = {5: 63, 7: 214, 11: 968, 13: 1689}
seen = {}
for line in sys.stdin.read().splitlines():
    m, _, body = line.partition(":")
    seen[int(m)] = [tuple(map(int, t)) for t in re.findall(r"(\d+),(\d+),(\d+)", body)]
assert sorted(seen) == sorted(SIZES), sorted(seen)
for m, triples in seen.items():
    assert len(triples) == len(set(triples)) == SIZES[m], (m, len(triples))
    assert set(triples) == projected(m, 2), m
print("Lean P_2(m) equals projected(m, 2) for m = 5, 7, 11, 13: sizes 63, 214, 968, 1689")
