#!/usr/bin/env python3
"""T-0051: for which moduli M is the window of Proposition 7e in P_4^M(m)?

For a prime p >= 5 with p = 2 (mod 3) and an odd m >= p + 2 let
w_p(m) = (0, p - 1, p + 1, 0, p - 1) mod m. For an odd M with 3m | M, P_4^M(m)
is the set of reductions mod m of the 4-edge walks of E(M) (paper, Sections 2
and 5). Claim 20 of admissible/NOTE.md states:

    w_p(m) lies in P_4^M(m)  if and only if  3 does not divide m,
                                             p < lpf(m) and p does not divide M.

This program checks the claim in two independent ways.

  (A) Construction. When the right-hand side holds, it builds the walk of the
      proof of claim 20 by the Chinese remainder theorem over the prime powers
      of M, and checks every edge against the definition of E(M) (function
      is_edge) and the reduction mod m. This is cheap, so it runs for large M.
  (B) Decision. For M up to a bound it decides membership of w_p(m) in
      P_4^M(m) exactly, by following the sets of lifts mod M layer by layer,
      and asserts that the answer equals the right-hand side (both directions).

Standard library only, written from the definition of E(M) in the paper
without importing the other checkers. Run with assertions on (no -O).

  python3 admissible/check_t0051.py              # CI, a few seconds
  python3 admissible/check_t0051.py --full       # larger ranges
  python3 admissible/check_t0051.py --wrong      # negative control, must fail
"""
import sys
from math import gcd

if not __debug__:
    raise SystemExit("run without -O: the checks are assertions")


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def lpf(n):
    assert n >= 2
    d = 2
    while d * d <= n:
        if n % d == 0:
            return d
        d += 1
    return n


def factor(n):
    """Prime powers of n as a dict prime -> exponent."""
    out = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def allowed_steps(M, r):
    """None if r has unit successors; otherwise the list of allowed primes q
    (r -> r + q - 1 mod M). Empty list: no successors."""
    if M % 3 == 0 and r % 3 == 1:
        return []
    g = gcd(r, M)
    if g == 1:
        return None
    q0 = lpf(g)
    return [q0] + [q for q in range(3, q0) if is_prime(q) and M % q]


def is_edge(M, r, s):
    """Is (r, s) an edge of E(M)? Straight from the definition."""
    steps = allowed_steps(M, r)
    d = (s - r + 1) % M  # the step value u or q, mod M
    if steps is None:
        return gcd(d, M) == 1
    return any(q % M == d for q in steps)


def successors_in_class(M, r, t, m):
    """Successors s of r in E(M) with s = t (mod m)."""
    steps = allowed_steps(M, r)
    if steps is None:
        u0 = (t - r + 1) % m
        return {(r + u - 1) % M for u in range(u0, M + u0, m) if gcd(u, M) == 1}
    return {(r + q - 1) % M for q in steps if (r + q - 1) % m == t % m}


def decide(m, M, w):
    """Exact membership of the window w (residues mod m) in P_{len(w)-1}^M(m)."""
    layer = {r for r in range(w[0] % m, M, m) if not (M % 3 == 0 and r % 3 == 1)}
    for t in w[1:]:
        nxt = set()
        for r in layer:
            nxt |= successors_in_class(M, r, t, m)
        if not nxt:
            return False
        layer = nxt
    return True


def crt(pairs):
    """Solve x = a (mod n) for coprime moduli; returns (x, product)."""
    x, n = 0, 1
    for a, k in pairs:
        # x + n * t = a (mod k)
        t = ((a - x) * pow(n, -1, k)) % k
        x, n = x + n * t, n * k
    return x % n, n


def construct(p, m, M):
    """The walk of the proof of claim 20 (requires 3 | M, m | M, p not | M)."""
    fac = factor(M)
    r0_parts, r3_parts = [], []
    for ell, a in fac.items():
        mod = ell ** a
        if ell == 3:
            a0, a3 = 2, 2
        elif m % ell == 0:
            a0, a3 = 0, 0
        else:
            # r0 avoids 0 and -(p + 1); r3 avoids 0 and r2 - 1 = r0 + p.
            a0 = next(x for x in range(1, ell) if (x + p + 1) % ell)
            a3 = next(x for x in range(1, ell) if (x - a0 - p) % ell)
        r0_parts.append((a0, mod))
        r3_parts.append((a3, mod))
    r0, n0 = crt(r0_parts)
    r3, n3 = crt(r3_parts)
    assert n0 == M and n3 == M
    return [r0, (r0 + p - 1) % M, (r0 + p + 1) % M, r3, (r3 + p - 1) % M]


def family(m):
    return [p for p in range(5, m - 1) if p % 3 == 2 and is_prime(p)]


def window(m, p):
    return tuple(x % m for x in (0, p - 1, p + 1, 0, p - 1))


def predicted(p, m, M):
    return m % 3 != 0 and p < lpf(m) and M % p != 0


def self_test():
    # |E(15)| = 38 and |E(105)| = 1,198 (paper, Theorems 1 and 4).
    for M, size in ((15, 38), (105, 1198)):
        assert sum(is_edge(M, r, s) for r in range(M) for s in range(M)) == size
    # Proposition 7b: (0, 4, 6, 0, 4) mod 7 is in P_4^21(7), not in P_4^105(7).
    assert decide(7, 21, (0, 4, 6, 0, 4)) and not decide(7, 105, (0, 4, 6, 0, 4))
    # walk195 of FamilyProj.lean: (26, 36, 38, 104, 114) is a walk of E(195).
    w = (26, 36, 38, 104, 114)
    assert all(is_edge(195, a, b) for a, b in zip(w, w[1:]))
    assert tuple(x % 13 for x in w) == (0, 10, 12, 0, 10)
    # is_edge rejects a non-edge: 26 -> 27 would be a step by 2.
    assert not is_edge(195, 26, 27)


def main(argv):
    full = "--full" in argv
    wrong = "--wrong" in argv
    for a in argv:
        if a not in ("--full", "--wrong"):
            raise SystemExit("unknown argument " + a)
    mmax, emax, mdec = (61, 151, 12000) if not full else (151, 401, 30000)
    self_test()
    print("self-test passed: |E(15)| = 38, |E(105)| = 1198, Prop. 7b, walk195")
    nbuilt = ndec = nin = 0
    for m in range(7, mmax + 1, 2):
        for p in family(m):
            w = window(m, p)
            base = 3 * m // gcd(3, m)
            for e in range(1, emax + 1, 2):
                M = base * e
                pred = predicted(p, m, M)
                if wrong:
                    pred = predicted(p, m, M) or (M % p == 0 and m % 3 != 0)
                if pred and M % p:
                    walk = construct(p, m, M)
                    assert all(is_edge(M, a, b) for a, b in zip(walk, walk[1:])), (p, m, M, walk)
                    assert tuple(x % m for x in walk) == w, (p, m, M, walk)
                    nbuilt += 1
                if M <= mdec:
                    got = decide(m, M, w)
                    assert got == pred, ("claim 20 fails", p, m, M, got)
                    ndec += 1
                    nin += got
    print("walks built and checked edge by edge: %d (odd m <= %d, M = lcm(3, m) e, odd e <= %d)"
          % (nbuilt, mmax, emax))
    print("exact decisions: %d (M <= %d), of which in P_4^M(m): %d; all agree with claim 20"
          % (ndec, mdec, nin))
    print("T-0051: all assertions passed")


if __name__ == "__main__":
    main(sys.argv[1:])
