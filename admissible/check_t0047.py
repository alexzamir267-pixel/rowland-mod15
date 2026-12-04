#!/usr/bin/env python3
"""T-0047: which projections remove the windows of Proposition 7e?

For an odd modulus m and a prime p >= 5 with p = 2 (mod 3) and m >= p + 2, let
w_p(m) = (0, p - 1, p + 1, 0, p - 1) mod m (Proposition 7e). For an odd multiple
M of m, P_4^M(m) is the set of reductions mod m of 4-edge walks in E(M)
(paper, Sections 2 and 5). With M0 = lcm(15, m) this program checks, for every
odd m in the given range and every such p:

  (a) w_p(m) lies in P_4^(M0)(m) if and only if p does not divide M0,
      3 does not divide m and p < lpf(m). (When 3 | m the residue
      p - 1 = 1 (mod 3) is not admissible. When m | c, lpf(c) <= lpf(m),
      so a step of p - 1 from residue 0 needs p <= lpf(m). p | M0 means
      p = 5 or p | m.)
  (b) w_p(m) does not lie in P_4^(M0 p)(m), nor in P_4^(L)(m) with
      L = lcm(3p, m) (claim 18 of admissible/NOTE.md proves this for every
      odd multiple of L);
  (c) for every other prime p' of the family with p' not dividing M0,
      w_p(m) lies in P_4^(M0 p')(m) whenever w_p(m) lies in P_4^(M0)(m).

It also checks P_4^(M1)(m) directly for m = 13, 17, 19, where M1 is M0 times
the primes of the family that do not divide M0.

Standard library only. Written from the definition of E(M) in the paper,
without the T-0038 checker. Run with assertions on (no -O).

  python3 admissible/check_t0047.py              # CI: odd m <= 45, about a minute
  python3 admissible/check_t0047.py --mmax=101   # full range of the note
  python3 admissible/check_t0047.py --wrong      # negative control, must fail
"""
import sys
from math import gcd

if not __debug__:
    raise SystemExit("run without -O: the checks are assertions")


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def lpf(n):
    i = 2
    while i * i <= n:
        if n % i == 0:
            return i
        i += 1
    return n


def successors(M, r, target=None, m=None):
    """Successors of r in E(M); if target is given, only those = target mod m."""
    if M % 3 == 0 and r % 3 == 1:
        return []
    g = gcd(r, M)
    if g == 1:
        if target is None:
            us = [u for u in range(1, M + 1) if gcd(u, M) == 1]
        else:
            u0 = (target - r + 1) % m
            us = [u for u in range(u0, M + u0, m) if gcd(u, M) == 1]
        out = {(r + u - 1) % M for u in us}
    else:
        q0 = lpf(g)
        ps = [q0] + [p for p in range(3, q0) if is_prime(p) and M % p]
        out = {(r + p - 1) % M for p in ps}
    if target is not None:
        out = {s for s in out if s % m == target}
    return sorted(out)


def edge_count(M):
    return sum(len(successors(M, r)) for r in range(M))


def in_projection(m, M, w):
    """Is the window w (a tuple of residues mod m) in P_{len(w)-1}^M(m)?"""
    assert M % m == 0
    layer = {r for r in range(w[0], M, m) if not (M % 3 == 0 and r % 3 == 1)}
    for t in w[1:]:
        nxt = set()
        for r in layer:
            nxt.update(successors(M, r, t, m))
        layer = nxt
        if not layer:
            return False
    return True


def projection_size(m, M, k):
    """|P_k^M(m)|, by extending prefixes with their sets of lifts."""
    front = {}
    for r in range(M):
        if M % 3 == 0 and r % 3 == 1:
            continue
        front.setdefault((r % m,), set()).add(r)
    succ = {r: successors(M, r) for r in range(M)}
    for _ in range(k):
        nxt = {}
        for t, ends in front.items():
            for r in ends:
                for s in succ[r]:
                    nxt.setdefault(t + (s % m,), set()).add(s)
        front = nxt
    return len(front)


def family(m):
    return [p for p in range(5, m - 1) if p % 3 == 2 and is_prime(p)]


def window(m, p):
    return tuple(x % m for x in (0, p - 1, p + 1, 0, p - 1))


def lcm(a, b):
    return a * b // gcd(a, b)


def self_test():
    # Sizes from the paper: |E(15)| = 38, |E(105)| = 1,198 (Theorem 4).
    assert edge_count(15) == 38
    assert edge_count(105) == 1198
    # |P_4^15(5)| = 775, |P_4^105(7)| = 6,447 and |P_4^21(7)| = 6,448
    # (claims 1, 12 of admissible/NOTE.md and T-0028).
    assert projection_size(5, 15, 4) == 775
    assert projection_size(7, 21, 4) == 6448
    assert projection_size(7, 105, 4) == 6447
    # Proposition 7b: (0, 4, 6, 0, 4) mod 7 is in P_4^21(7) but not in P_4^105(7).
    assert in_projection(7, 21, (0, 4, 6, 0, 4))
    assert not in_projection(7, 105, (0, 4, 6, 0, 4))
    # A window of the orbit itself: 5, 9, 11, 21, 23 mod 7.
    assert in_projection(7, 105, tuple(c % 7 for c in (5, 9, 11, 21, 23)))


def main(argv):
    mmax = 45
    wrong = False
    for a in argv:
        if a.startswith("--mmax="):
            mmax = int(a.split("=", 1)[1])
        elif a == "--wrong":
            wrong = True
        else:
            raise SystemExit("unknown argument " + a)
    self_test()
    print("self-test passed: |E(15)| = 38, |E(105)| = 1198, P_4 sizes 775, 6448, 6447")
    npairs = nremoved = 0
    for m in range(7, mmax + 1, 2):
        fam = family(m)
        if not fam:
            continue
        M0 = lcm(15, m)
        free = [p for p in fam if M0 % p]
        row = []
        for p in fam:
            w = window(m, p)
            in0 = in_projection(m, M0, w)
            expect0 = (M0 % p != 0 and m % 3 != 0 and p < lpf(m))
            if wrong:
                expect0 = not expect0
            assert in0 == expect0, ("(a) fails", m, p, in0)
            assert not in_projection(m, M0 * p if M0 % p else M0, w), ("(b) fails", m, p)
            assert not in_projection(m, lcm(3 * p, m), w), ("(b) fails at L", m, p)
            others = []
            if in0:
                for q in free:
                    if q != p:
                        assert in_projection(m, M0 * q, w), ("(c) fails", m, p, q)
                        others.append(q)
            npairs += 1
            nremoved += in0
            row.append("p=%d:%s" % (p, "in" if in0 else "out"))
        print("m=%d M0=%d family %s; (a), (b), (c) hold" % (m, M0, " ".join(row)))
    print("pairs (m, p) checked: %d; windows in P_4^(M0)(m) removed by M0 p: %d" % (npairs, nremoved))
    # Direct check with M1 = M0 times all free primes, m = 13, 17, 19.
    for m in (13, 17, 19):
        if m > mmax:
            continue
        M0 = lcm(15, m)
        M1 = M0
        for p in family(m):
            if M1 % p:
                M1 *= p
        for p in family(m):
            assert not in_projection(m, M1, window(m, p)), ("M1 fails", m, p)
        print("m=%d M1=%d: no window of F(m) in P_4^(M1)(m)" % (m, M1))
    print("T-0047: all assertions passed")


if __name__ == "__main__":
    main(sys.argv[1:])
