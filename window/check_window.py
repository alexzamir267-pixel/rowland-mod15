#!/usr/bin/env python3
"""T-0030: the window (0, 4, 6, 0, 4) is excluded modulo every m >= 7.

Notation of paper/residue-windows.md: E(M) is the one-step candidate edge set (Section 2),
and for m | M with M/m odd, P_k^M(m) is the set of reductions mod m of the k-edge walks of
E(M). The script builds E(M) from the definition (its own construction, cross-checked
against lift/check_deep.py) and asserts:

  * for every odd m in [7, 200] prime to 15, W = (0, 4, 6, 0, 4) lies in P_4^(3m)(m) but not
    in P_4^(15m)(m), and for odd m in [7, 200] divisible by 3 or 5 it is not in
    P_4^(3m)(m) [computed];
  * m = 11 and m = 13: P_4^(3m)(m) minus P_4^(15m)(m) is exactly {W}, with the sizes below,
    and modulus 1155 (for 11) gives no further loss at k = 4;
  * m = 7: moduli 105 and 1155 give the same sets for k <= 6; every window of length 6
    and 7 lost between moduli 21 and 105 contains W (6 and 39 windows); same for m = 11
    at length 6 (10 windows);
  * m = 5: moduli 15, 105, 165, 195 and 1155 give the same sets for k <= 6;
  * no five consecutive states of the 5,000-state certified prefix are congruent to W
    modulo any m in [7, 300] (a sanity check of the Lean theorem window_excluded).

Standard library only. Usage:
  python3 window/check_window.py          asserts the table
  python3 window/check_window.py --wrong  asserts W in P_4^165(11); must exit non-zero
"""
import sys
from math import gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
W = (0, 4, 6, 0, 4)


def least_prime_factors(n):
    """lpf[d] for 2 <= d <= n."""
    lp = list(range(n + 1))
    for i in range(2, int(n ** 0.5) + 1):
        if lp[i] == i:
            for j in range(i * i, n + 1, i):
                if lp[j] == j:
                    lp[j] = i
    return lp


def edges(M):
    """E(M) as a dict vertex -> list of successors.

    Vertex r stands for odd admissible states c = r (mod M); r = 1 (mod 3) is dropped
    when 3 | M. If gcd(r, M) = 1, lpf(c) can be any unit mod M (Dirichlet), so the
    successors are r + u - 1 for units u. Otherwise lpf(c) is q0 = lpf(gcd(r, M)) or an
    odd prime p < q0 not dividing M.
    """
    lp = least_prime_factors(M)
    primes = [p for p in range(3, M + 1) if lp[p] == p]
    units = [u for u in range(1, M) if gcd(u, M) == 1]
    out = {}
    for r in range(M):
        if M % 3 == 0 and r % 3 == 1:
            continue
        g = gcd(r, M)
        if g == 1:
            out[r] = sorted({(r + u - 1) % M for u in units})
        else:
            q0 = lp[g]
            ps = [q0] + [p for p in primes if p < q0 and M % p != 0]
            out[r] = sorted({(r + p - 1) % M for p in ps})
    return out


def projections(m, M, K):
    """[P_1, ..., P_K]: P_k = set of k-step projected windows; fibres kept as bitmasks."""
    assert M % m == 0 and (M // m) % 2 == 1
    succ = edges(M)
    smask = {v: sum(1 << w for w in ws) for v, ws in succ.items()}
    rmask = [sum(1 << w for w in range(a, M, m)) for a in range(m)]
    layer = {}
    for v in succ:
        layer[(v % m,)] = layer.get((v % m,), 0) | (1 << v)
    sets = []
    for _ in range(K):
        nxt = {}
        for key, ends in layer.items():
            union, x = 0, ends
            while x:
                low = x & -x
                union |= smask[low.bit_length() - 1]
                x ^= low
            for a in range(m):
                hit = union & rmask[a]
                if hit:
                    nxt[key + (a,)] = hit
        layer = nxt
        sets.append(set(layer))
    return sets


def is_window(w, m, M):
    """True if w (residues mod m) is the reduction of some walk of E(M)."""
    succ = edges(M)
    ends = {v for v in succ if v % m == w[0] % m}
    for a in w[1:]:
        ends = {x for v in ends for x in succ[v] if x % m == a % m}
    return bool(ends)


def contains_w(t):
    return any(tuple(t[i:i + 5]) == W for i in range(len(t) - 4))


def main():
    wrong = "--wrong" in sys.argv[1:]

    # Cross-check the edge construction against lift/check_deep.py.
    sys.path.insert(0, str(ROOT / "lift"))
    from check_deep import successors  # noqa: E402
    for M in (15, 21, 33, 105, 165):
        assert {v: set(s) for v, s in edges(M).items()} == successors(M), M

    if wrong:
        assert is_window(W, 11, 165), "W is not in P_4^165(11)"

    for m in range(7, 201):
        if gcd(m, 30) == 1:
            assert is_window(W, m, 3 * m), m
            assert not is_window(W, m, 15 * m), m
        elif m % 2 == 1:
            assert not is_window(W, m, 3 * m), m
    print("odd m in [7, 200]: W in P_4^(3m)(m) minus P_4^(15m)(m) if m is prime to 15, else not in P_4^(3m)(m)")

    for m, sizes in ((11, [104, 968, 9014, 83936]), (13, [149, 1689, 19151, 217136])):
        a = projections(m, 3 * m, 4)
        b = projections(m, 15 * m, 4)
        assert [len(s) for s in a] == sizes, (m, [len(s) for s in a])
        assert [len(s) for s in b] == sizes[:3] + [sizes[3] - 1], m
        assert a[:3] == b[:3] and a[3] - b[3] == {W}, m
        print(f"m={m}: |P_k^{3 * m}| = {sizes}, P_4^{15 * m} loses only {W}")
    c = projections(11, 1155, 4)
    assert c == projections(11, 165, 4)
    print("m=11: modulus 1155 gives the same sets as 165 for k <= 4")

    p21 = projections(7, 21, 6)
    p105 = projections(7, 105, 6)
    p1155 = projections(7, 1155, 6)
    assert p105 == p1155
    assert [len(s) for s in p21] == [39, 214, 1175, 6448, 35383, 194162]
    assert [len(s) for s in p105] == [39, 214, 1175, 6447, 35377, 194123]
    for k, n_lost in ((3, 1), (4, 6), (5, 39)):
        lost = p21[k] - p105[k]
        assert len(lost) == n_lost and all(contains_w(t) for t in lost), k
    print("m=7: moduli 105 and 1155 agree for k <= 6; all 1 + 6 + 39 lost windows contain W")

    q33 = projections(11, 33, 5)
    q165 = projections(11, 165, 5)
    lost = q33[4] - q165[4]
    assert len(lost) == 10 and all(contains_w(t) for t in lost)
    print("m=11: the 10 windows of length 6 lost from 33 to 165 all contain W")

    base = projections(5, 15, 6)
    assert [len(s) for s in base] == [18, 63, 221, 775, 2718, 9530]
    for M in (105, 165, 195, 1155):
        assert projections(5, M, 6) == base, M
    print("m=5: moduli 15, 105, 165, 195, 1155 agree for k <= 6")

    sys.path.insert(0, str(ROOT))
    from verify import replay_certificate  # noqa: E402
    states = replay_certificate(ROOT / "certificate_ext.json")
    assert len(states) == 5000
    for m in range(7, 301):
        res = [x % m for x in states]
        assert not any(tuple(res[i:i + 5]) == W for i in range(len(res) - 4)), m
    print("prefix 5000: no occurrence of W modulo any m in [7, 300]")
    print("T-0030: all assertions passed")


if __name__ == "__main__":
    main()
