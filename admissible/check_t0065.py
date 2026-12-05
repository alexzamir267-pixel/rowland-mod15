"""T-0065: explicit walks for the sufficiency halves of claims 25 and 30 (admissible/NOTE.md, claim 31).

M0 = lcm(15, m) for odd m.  Two families of windows of length 4 (Proposition 7f):

  h_{p,a}(m) = (a, a + p - 1, a + p + 1, a, a + p - 1)  p prime, p = 2 (mod 3), gcd(a, m) > 1
  g_{p,a}(m) = (a, a + p - 1, a - 2,     a, a + p - 1)  p prime >= 7, p = 1 (mod 3), 3 | m,
                                                       a = 2 (mod 3), gcd(a, m) > 1 with every
                                                       prime factor of gcd(a, m) larger than p

Claim 31 (proved-informal in the NOTE) gives, for every window that satisfies the
criterion of claim 30 (for h) or of claim 25 (for g), an explicit walk r_0 -> ... -> r_4
of E(M0) whose reduction mod m is the window.  The walk is fixed by its residues mod m,
mod 3 and mod 5 (Chinese remainder theorem):

  h: r_0 = a, r_3 = a (mod m); r_0 = r_3 = 2 (mod 3); r_0 = x, r_3 = y (mod 5) with
     x != 0, x != -(p + 1), y != 0, y != x + p (only when 5 does not divide m);
     r_1 = r_0 + p - 1, r_2 = r_1 + 2, r_4 = r_3 + p - 1.
  g: r_0 = a (mod m), r_0 = 2 (mod 3); r_2 = a - 2 (mod m), r_2 = 0 (mod 3);
     r_0 = x, r_2 = y (mod 5) with x != 0, x != 1 - p, y != x + p - 2, y != -2
     (only when 5 does not divide m); r_1 = r_0 + p - 1, r_3 = r_2 + 2, r_4 = r_3 + p - 1.

This script builds that walk for every window of both families satisfying the criterion,
for every odd m <= MMAX, and tests each edge against the definition of E(M0) in Section 2
of paper/residue-windows.md (an independent test: it does not know which step the
construction intended).  For odd m <= DMAX it also decides membership in P_4^(M0)(m) of
every window of both families by an exact layer search and asserts that it holds exactly
when the criterion holds (the necessity halves are proved-informal in claims 25 and 30).

Standard library only; it does not import the other checkers.  Run with assertions on.

  python3 admissible/check_t0065.py               # CI: MMAX = 405, DMAX = 99
  python3 admissible/check_t0065.py --wrong       # negative control, must fail: the
                                                  # gcd(a + p + 1, m) = 1 condition dropped
"""
import sys
from math import gcd

assert __debug__, "run with assertions on"


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


PR = primes_upto(3000)


def lpf(n):
    for q in PR:
        if n % q == 0:
            return q
    raise AssertionError("no small factor")


def lcm(x, y):
    return x * y // gcd(x, y)


def is_vertex(r, M):
    return 0 <= r < M and not (M % 3 == 0 and r % 3 == 1)


def is_edge(r, s, M):
    """(r, s) in E(M), straight from the definition in Section 2."""
    if not (is_vertex(r, M) and is_vertex(s, M)):
        return False
    d = (s - r + 1) % M  # the step class: s = r + d - 1
    g = gcd(r, M)
    if g == 1:
        return gcd(d, M) == 1
    q0 = lpf(g)
    allowed = {q0 % M} | {q % M for q in PR if 3 <= q < q0 and M % q}
    return d in allowed


def crt(conds, M):
    """Least r in [0, M) with r = v (mod n) for every (n, v) in conds; conds[0] has n = m."""
    m, v0 = conds[0]
    hits = [r for r in range(v0 % m, M, m) if all(r % n == v % n for n, v in conds)]
    assert hits, conds
    return hits[0]


def walk_h(p, a, m):
    M = lcm(15, m)
    if m % 5:
        x = next(t for t in range(1, 5) if (t + p + 1) % 5)
        y = next(t for t in range(1, 5) if (t - x - p) % 5)
        five0, five3 = [(5, x)], [(5, y)]
    else:
        five0 = five3 = []
    r0 = crt([(m, a), (3, 2)] + five0, M)
    r3 = crt([(m, a), (3, 2)] + five3, M)
    r1 = (r0 + p - 1) % M
    r2 = (r1 + 2) % M
    r4 = (r3 + p - 1) % M
    return M, (r0, r1, r2, r3, r4)


def walk_g(p, a, m):
    M = lcm(15, m)
    if m % 5:
        x = next(t for t in range(1, 5) if (t + p - 1) % 5)
        y = next(t for t in range(5) if (t - x - p + 2) % 5 and (t + 2) % 5)
        five0, five2 = [(5, x)], [(5, y)]
    else:
        five0 = five2 = []
    r0 = crt([(m, a), (3, 2)] + five0, M)
    r2 = crt([(m, a - 2), (3, 0)] + five2, M)
    r1 = (r0 + p - 1) % M
    r3 = (r2 + 2) % M
    r4 = (r3 + p - 1) % M
    return M, (r0, r1, r2, r3, r4)


SUCC = {}


def succ(r, M):
    key = (r, M)
    if key not in SUCC:
        SUCC[key] = frozenset(s for s in range(M) if is_edge(r, s, M))
    return SUCC[key]


def member(w, m, M):
    """Exact: is the window w (residues mod m) the reduction of a walk of E(M)?"""
    layer = {r for r in range(w[0], M, m) if is_vertex(r, M)}
    for t in w[1:]:
        layer = {s for r in layer for s in succ(r, M) if s % m == t}
        if not layer:
            return False
    return True


def h_windows(m):
    for p in PR:
        if p > m - 2:
            break
        if p < 5 or p % 3 != 2:
            continue
        for a in range(m):
            if gcd(a, m) > 1:
                yield p, a, tuple(v % m for v in (a, a + p - 1, a + p + 1, a, a + p - 1))


def g_windows(m):
    if m % 3:
        return
    for p in PR:
        if p > m - 2:
            break
        if p < 7 or p % 3 != 1:
            continue
        for a in range(m):
            g = gcd(a, m)
            if a % 3 == 2 and g > 1 and lpf(g) > p:
                yield p, a, tuple(v % m for v in (a, a + p - 1, a - 2, a, a + p - 1))


def crit_h(p, a, m, wrong=False):
    M = lcm(15, m)
    ok = M % p != 0 and (m % 3 or a % 3 == 2) and p < lpf(gcd(a, m))
    return ok and (wrong or gcd(a + p + 1, m) == 1)


def crit_g(p, a, m):
    return m % p != 0 and gcd(a + p - 1, m) == 1


def main():
    wrong = "--wrong" in sys.argv
    mmax, dmax = 405, 99
    for arg in sys.argv[1:]:
        if arg.startswith("--mmax="):
            mmax = int(arg.split("=")[1])
        if arg.startswith("--dmax="):
            dmax = int(arg.split("=")[1])

    # Self-test of is_edge against known facts: |E(15)| = 38, |E(105)| = 1,198 (Theorem 4).
    for M, size in ((15, 38), (105, 1198)):
        assert sum(is_edge(r, s, M) for r in range(M) for s in range(M)) == size
    # The Lean walks: (11, 17, 9, 11, 17) is a walk of E(165) (walk165).
    assert all(is_edge(r, s, 165) for r, s in zip((11, 17, 9, 11, 17), (17, 9, 11, 17)))

    built = {"h": 0, "g": 0}
    decided = {"h": [0, 0], "g": [0, 0]}
    for m in range(5, mmax + 1, 2):
        for fam, gen, walk in (("h", h_windows, walk_h), ("g", g_windows, walk_g)):
            for p, a, w in gen(m):
                c = crit_h(p, a, m, wrong) if fam == "h" else crit_g(p, a, m)
                if c:
                    M, r = walk(p, a, m)
                    assert tuple(v % m for v in r) == w, (fam, m, p, a, r)
                    for i in range(4):
                        assert is_edge(r[i], r[i + 1], M), (fam, m, p, a, r, i)
                    built[fam] += 1
                if m <= dmax:
                    inside = member(w, m, lcm(15, m))
                    exact = crit_h(p, a, m) if fam == "h" else crit_g(p, a, m)
                    assert inside == exact, (fam, m, p, a, inside, exact)
                    decided[fam][inside] += 1
    print(f"odd m <= {mmax}: explicit walks built and checked edge by edge: "
          f"h {built['h']}, g {built['g']}")
    print(f"odd m <= {dmax}: exact membership equals the criterion for every window: "
          f"h {sum(decided['h'])} ({decided['h'][1]} inside), "
          f"g {sum(decided['g'])} ({decided['g'][1]} inside)")


if __name__ == "__main__":
    main()
