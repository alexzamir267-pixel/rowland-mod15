#!/usr/bin/env python3
"""T-0028: projecting from modulus 105 sharpens the four-step bound mod 7.

P_k^M(m) is the set of reductions mod m of the walks with k edges in E(M) (Section 5 of
paper/residue-windows.md; M = 3m there). The script builds E(M) from its definition,
computes P_k^M(m) by a fibre dynamic programme (projected tuple -> set of current vertices
mod M), and asserts:

  * mod 7: |P_k^21| = 39, 214, 1,175, 6,448 and |P_k^105| = 39, 214, 1,175, 6,447 for
    k = 1..4; the only window lost is (0, 4, 6, 0, 4) [computed];
  * the window (0, 4, 6, 0, 4) is a walk of E(7) and of E(21), so neither one-step bound
    excludes it;
  * mod 5 (k <= 5) and mod 15 (k <= 4): modulus 105 gives the same sets as 15;
  * on the 5,000-state certified prefix, every 4-step window mod 7 lies in P_4^105(7).

Standard library only. Usage:
  python3 lift/check_deep.py          asserts the table
  python3 lift/check_deep.py --wrong  asserts |P_4^105(7)| = 6,448; must exit non-zero
"""
import sys
from math import gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

WINDOW = (0, 4, 6, 0, 4)


def primes_below(n):
    sieve = bytearray([1]) * max(n, 2)
    sieve[0] = sieve[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
    return [i for i in range(n) if sieve[i]]


def successors(M):
    """E(M) as a dict vertex -> set of successors (Section 2 of the paper)."""
    primes = primes_below(M + 1)
    out = {}
    for r in range(M):
        if M % 3 == 0 and r % 3 == 1:
            continue
        g = gcd(r, M)
        if g == 1:
            out[r] = {(r + u - 1) % M for u in range(1, M) if gcd(u, M) == 1}
        else:
            q0 = min(p for p in primes if g % p == 0)
            out[r] = {(r + p - 1) % M for p in primes
                      if p == q0 or (3 <= p < q0 and M % p != 0)}
    return out


def projected(m, M, K):
    """Return [P_1, ..., P_K] where P_k is the set of reductions mod m of k-edge walks in E(M)."""
    assert M % m == 0
    succ = successors(M)
    layer = {}
    for v in succ:
        layer.setdefault((v % m,), set()).add(v)
    sets = []
    for _ in range(K):
        nxt = {}
        for key, ends in layer.items():
            for v in ends:
                for w in succ.get(v, ()):
                    nxt.setdefault(key + (w % m,), set()).add(w)
        layer = nxt
        sets.append(set(layer))
    return sets


def main():
    wrong = "--wrong" in sys.argv[1:]

    p21 = projected(7, 21, 4)
    p105 = projected(7, 105, 4)
    sizes21 = [len(s) for s in p21]
    sizes105 = [len(s) for s in p105]
    print(f"m=7 M=21 sizes={sizes21}")
    print(f"m=7 M=105 sizes={sizes105}")
    assert sizes21 == [39, 214, 1175, 6448], sizes21
    expected105 = [39, 214, 1175, 6448 if wrong else 6447]
    assert sizes105 == expected105, sizes105
    for k in range(3):
        assert p21[k] == p105[k], k
    assert p105[3] <= p21[3]
    assert p21[3] - p105[3] == {WINDOW}, p21[3] - p105[3]

    # The lost window is a walk of E(7) itself and a projected walk of E(21).
    e7 = successors(7)
    assert all(WINDOW[i + 1] in e7[WINDOW[i]] for i in range(4))
    assert WINDOW in p21[3]

    for m, M0, K in ((5, 15, 5), (15, 15, 4)):
        a = projected(m, M0, K)
        b = projected(m, 105, K)
        assert [len(s) for s in a] == [len(s) for s in b] and a == b, (m, K)
        print(f"m={m} M={M0} and M=105 agree for k <= {K}: sizes={[len(s) for s in a]}")

    sys.path.insert(0, str(ROOT))
    from verify import replay_certificate  # noqa: E402
    states = replay_certificate(ROOT / "certificate_ext.json")
    assert len(states) == 5000
    res = [x % 7 for x in states]
    observed = {tuple(res[i:i + 5]) for i in range(len(res) - 4)}
    assert observed <= p105[3]
    assert WINDOW not in observed
    print(f"prefix 5000: observed 4-step windows mod 7 = {len(observed)} of {len(p105[3])}")
    print("T-0028: P_4(7) from modulus 105 is P_4(7) from 21 minus (0, 4, 6, 0, 4)")


if __name__ == "__main__":
    main()
