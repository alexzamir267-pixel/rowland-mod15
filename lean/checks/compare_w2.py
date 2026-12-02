"""Compare the Lean set W2 (stdin, from checks/W2.lean) with the 157 triples of verify.py."""
import re
import sys
from math import gcd

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

edges = set()
for r in range(15):
    if r % 3 == 1:
        continue
    if r % 3 == 0:
        units = [3]
    elif r % 5 == 0:
        units = [5]
    else:
        units = [u for u in range(15) if gcd(u, 15) == 1]
    edges.update((r, (r + u - 1) % 15) for u in units)
allowed = {(a, b, d) for a, b in edges for s, d in edges if b == s}
lean = [tuple(map(int, t)) for t in re.findall(r"(\d+),(\d+),(\d+)", sys.stdin.read())]
assert len(lean) == len(set(lean)) == 157, len(lean)
assert set(lean) == allowed
print("W2 in Lean equals the 157 triples of verify.py")
