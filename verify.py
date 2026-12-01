"""Run with Python 3.8+; no dependencies. Do not run with -O."""
import json
from pathlib import Path
from math import gcd, prod

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

data = json.loads(Path(__file__).with_name("certificate.json").read_text())
primes = {2}

def factors(n, pairs):
    assert pairs and all(p in primes and e >= 1 for p, e in pairs)
    assert prod(p**e for p, e in pairs) == n
    return min(p for p, e in pairs)

for n, a, pairs in data["lucas"]:
    assert n > 2 and n not in primes
    factors(n - 1, pairs)
    assert pow(a, n - 1, n) == 1
    assert all(pow(a, (n - 1)//q, n) != 1 for q, _ in pairs)
    primes.add(n)

c = 5
residues = [c % 15]
assert len(data["steps"]) == 2865
for step in data["steps"]:
    if isinstance(step, int):
        p = step
        assert 2 <= p < 1000 and c % p == 0
        assert all(c % d for d in range(2, p))
    else:
        p = factors(c, step)
    c += p - 1
    residues.append(c % 15)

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
allowed = {(a,b,d) for a,b in edges for s,d in edges if b == s}
windows = list(zip(residues, residues[1:], residues[2:]))
assert len(edges) == 38 and len(allowed) == 157
assert set(windows) == allowed
assert allowed - set(windows[:-1]) == {(14,2,5)}
assert windows[-1] == (14,2,5)
print("states=2866 edges=38 triples=157 previous=156 last=(14,2,5)")
