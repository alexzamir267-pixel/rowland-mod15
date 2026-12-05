"""T-0069: exact membership test for the criteria of claims 25 and 30 at many moduli M.

The Lean theorems family_a_iff and family_g_iff (lean/RowlandMod15/FamilyIff.lean) state the
criteria of claims 30 and 25 of admissible/NOTE.md as equivalences for every odd M with
m | M and 3 | M (not only M0 = lcm(15, m)):

  h_{p,a}(m) = (a, a+p-1, a+p+1, a, a+p-1) mod m, p prime, p >= 5, p = 2 (mod 3),
      m >= p + 2, gcd(a, m) >= 2:  in P_4^M(m)  iff  (3 | m => a = 2 mod 3),
      p < lpf(gcd(a, m)), gcd(a + p + 1, m) = 1 and p does not divide M;
  g_{p,a}(m) = (a, a+p-1, a-2, a, a+p-1) mod m, p prime, p >= 5, p = 1 (mod 3),
      m >= p + 2, 3 | m, gcd(a, m) >= 2:  in P_4^M(m)  iff  a = 2 (mod 3),
      p < lpf(gcd(a, m)), gcd(a + p - 1, m) = 1 and p does not divide M.

This script builds E(M) from the definition in Section 2 of paper/residue-windows.md and
decides membership of every window of both families exactly (layer by layer over the
vertices with the prescribed residues), for every odd m <= MMAX and the moduli
M = L, 5 L, 3 L, p L and q L, where L = lcm(3, m) and q is the least prime >= 7 not
dividing L and different from p.  It asserts that exact membership equals the criterion.
Standard library only; it does not import the other checkers.  Run with assertions on.

  python3 admissible/check_t0069.py            # CI: MMAX = 151 (about 5 s)
  python3 admissible/check_t0069.py --mmax=N
  python3 admissible/check_t0069.py --wrong    # negative control, must fail: the condition
                                               # gcd(a + p + 1, m) = 1 dropped
"""
import sys
from math import gcd

assert __debug__, "run with assertions on"


def lpf(n):
    assert n >= 2
    d = 2
    while d * d <= n:
        if n % d == 0:
            return d
        d += 1
    return n


def is_prime(n):
    return n >= 2 and lpf(n) == n


def succs(M, r):
    """Successors of r in E(M), Section 2: none from r = 1 (mod 3) when 3 | M; from a unit
    r the steps r + u - 1 for every unit u mod M; otherwise r + q - 1 for q = lpf(gcd(r, M))
    and for every prime 3 <= q < lpf(gcd(r, M)) not dividing M."""
    if M % 3 == 0 and r % 3 == 1:
        return []
    g = gcd(r, M)
    if g == 1:
        return [(r + u - 1) % M for u in range(M) if gcd(u, M) == 1]
    q0 = lpf(g)
    qs = [q0] + [q for q in range(3, q0) if is_prime(q) and M % q]
    return [(r + q - 1) % M for q in qs]


def member(M, m, window, cache):
    """Exact: is window (a tuple of residues mod m) the reduction of a walk in E(M)?"""
    layer = [r for r in range(window[0], M, m)]
    for target in window[1:]:
        nxt = set()
        for r in layer:
            key = (M, r)
            if key not in cache:
                cache[key] = succs(M, r)
            for t in cache[key]:
                if t % m == target:
                    nxt.add(t)
        layer = nxt
        if not layer:
            return False
    return True


def criterion_h(m, M, p, a, wrong):
    c = ((m % 3 != 0 or a % 3 == 2) and p < lpf(gcd(a, m)) and M % p != 0)
    if not wrong:
        c = c and gcd(a + p + 1, m) == 1
    return c


def criterion_g(m, M, p, a):
    return (a % 3 == 2 and p < lpf(gcd(a, m)) and gcd(a + p - 1, m) == 1 and M % p != 0)


def moduli(m, p):
    L = m * 3 // gcd(m, 3)
    q = 7
    while L % q == 0 or q == p or not is_prime(q):
        q += 2
    return sorted({L, 5 * L, 3 * L, p * L, q * L})


def self_test():
    # |E(15)| = 38 and |E(105)| = 1,198 (Theorem 4); walks of the Lean files.
    assert sum(len(set(succs(15, r))) for r in range(15)) == 38
    assert sum(len(set(succs(105, r))) for r in range(105)) == 1198

    def is_walk(M, w):
        return all(w[i + 1] in succs(M, w[i]) for i in range(len(w) - 1))
    assert is_walk(165, [11, 17, 9, 11, 17])          # walk165
    assert is_walk(195, [26, 36, 38, 26, 36])         # walk195_a
    assert is_walk(195, [26, 36, 38, 104, 114])       # walk195
    assert member(195, 39, (26, 36, 38, 26, 36), {})
    assert not member(195, 65, (13, 23, 25, 13, 23), {})
    assert not member(195, 195, (104, 110, 102, 104, 110), {})


def main():
    mmax = 151
    wrong = "--wrong" in sys.argv
    for arg in sys.argv[1:]:
        if arg.startswith("--mmax="):
            mmax = int(arg.split("=")[1])
    self_test()
    n_h = n_g = inside_h = inside_g = 0
    for m in range(7, mmax + 1, 2):
        for p in range(5, m - 1):
            if not is_prime(p) or p % 3 == 0:
                continue
            for M in moduli(m, p):
                cache = {}
                for a in range(m):
                    if gcd(a, m) < 2:
                        continue
                    if p % 3 == 2:
                        w = tuple(x % m for x in (a, a + p - 1, a + p + 1, a, a + p - 1))
                        got = member(M, m, w, cache)
                        want = criterion_h(m, M, p, a, wrong)
                        assert got == want, ("h", p, m, M, a, got, want)
                        n_h += 1
                        inside_h += got
                    elif m % 3 == 0:
                        w = tuple(x % m for x in (a, a + p - 1, a - 2, a, a + p - 1))
                        got = member(M, m, w, cache)
                        want = criterion_g(m, M, p, a)
                        assert got == want, ("g", p, m, M, a, got, want)
                        n_g += 1
                        inside_g += got
    print(f"odd m <= {mmax}: {n_h} (window h, M) pairs, {inside_h} inside; "
          f"{n_g} (window g, M) pairs, {inside_g} inside; exact membership equals the "
          f"criteria of family_a_iff and family_g_iff")


if __name__ == "__main__":
    main()
