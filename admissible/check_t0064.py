"""T-0064: which projections keep the windows of claim 27 (admissible/NOTE.md, claim 29).

For odd m, a prime p with 5 <= p <= m - 2 and p = 2 (mod 3), and a residue a mod m
with gcd(a, m) > 1, let

    h_{p,a}(m) = (a, a + p - 1, a + p + 1, a, a + p - 1) mod m.

Claim 27 [proved-lean, family_a_excluded]: no admissible integer has this window.
Claim 29 [proved-lean, family_a_proj]: if M is odd, m | M and 3p | M, then h_{p,a}(m)
is not in P_4^M(m).  This script checks claim 29 for M = M0 * p, M0 = lcm(15, m), and
computes, for every odd m <= MMAX, which windows of the family lie in P_4^(M0)(m).
Claim 30: h_{p,a}(m) lies in P_4^(M0)(m) if and only if p does not divide M0, a = 2
(mod 3) when 3 | m, p < lpf(gcd(a, m)) and gcd(a + p + 1, m) = 1 (necessity
proved-informal in the NOTE; the equivalence is asserted here).  It also checks
that each of them is kept by the projections M0 * r for the first NOTHER odd
primes r != p not dividing M0 (so p | M is what removes it).

Membership in P_4^M(m) is decided layer by layer: the layer i is the set of residues
r mod M with r = w_i (mod m) reachable by a walk of E(M) whose reduction matches the
first i + 1 entries of w.  Standard library only; it does not import the other
checkers.  Run with assertions on.

  python3 admissible/check_t0064.py            # CI: m <= 99 (about 2 s)
  python3 admissible/check_t0064.py --mmax=201 # about 12 s, 30,261 windows
  python3 admissible/check_t0064.py --wrong    # negative control, must fail
"""
import sys
from math import gcd


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


PR = primes_upto(2000)
PRSET = set(PR)


def lpf(n):
    for q in PR:
        if n % q == 0:
            return q
    raise AssertionError("n has no small factor")


def lcm(x, y):
    return x * y // gcd(x, y)


def member(w, m, M):
    """Is the window w (residues mod m) the reduction of a walk of E(M)?"""
    assert M % m == 0 and M % 2 == 1
    three = M % 3 == 0
    layer = {r for r in range(w[0], M, m) if not (three and r % 3 == 1)}
    for target in w[1:]:
        cands = [t for t in range(target, M, m) if not (three and t % 3 == 1)]
        nxt = set()
        for r in layer:
            g = gcd(r, M)
            if g == 1:
                # successors r + u - 1 with u a unit mod M
                for t in cands:
                    if t not in nxt and gcd((t - r + 1) % M, M) == 1:
                        nxt.add(t)
            else:
                q0 = lpf(g)
                steps = [q0] + [q for q in PR if 3 <= q < q0 and M % q != 0]
                for q in steps:
                    t = (r + q - 1) % M
                    if t % m == target and not (three and t % 3 == 1):
                        nxt.add(t)
        layer = nxt
        if not layer:
            return False
    return True


def family(m):
    """All windows h_{p,a}(m) of claim 27, as (p, a, window)."""
    out = []
    for p in PR:
        if p > m - 2:
            break
        if p < 5 or p % 3 != 2:
            continue
        for a in range(m):
            if gcd(a, m) == 1:
                continue
            w = (a, (a + p - 1) % m, (a + p + 1) % m, a, (a + p - 1) % m)
            out.append((p, a, w))
    return out


def main():
    mmax = 99
    nother = 3
    wrong = False
    for arg in sys.argv[1:]:
        if arg.startswith("--mmax="):
            mmax = int(arg.split("=")[1])
        elif arg == "--wrong":
            wrong = True
        else:
            raise SystemExit("unknown argument " + arg)
    # membership test against walks known from Lean (walk195, walk165, walk195_a)
    assert member((0, 10, 12, 0, 10), 13, 195) and not member((0, 10, 12, 0, 10), 13, 2145)
    assert member((11, 17, 9, 11, 17), 33, 165) and not member((11, 17, 9, 11, 17), 33, 1155)
    assert member((26, 36, 38, 26, 36), 39, 195) and not member((26, 36, 38, 26, 36), 39, 2145)
    total = inside = 0
    rows = []
    for m in range(7, mmax + 1, 2):
        M0 = lcm(15, m)
        fam = family(m)
        ins = []
        for p, a, w in fam:
            total += 1
            if member(w, m, M0):
                ins.append((p, a, w))
        for p, a, w in ins:
            inside += 1
            # claim 29 (proved-lean) for M = M0 * p: removed
            assert M0 % p != 0, (m, p, a)
            assert not member(w, m, M0 * p), ("claim 29 fails", m, p, a)
            # other primes r keep the window
            others = [r for r in PR if r > 2 and r != p and M0 % r != 0][:nother]
            for r in others:
                assert member(w, m, M0 * r), ("removed by another prime", m, p, a, r)
        # claim 30 (computed): criterion for membership in P_4^(M0)(m)
        for p, a, w in fam:
            g = gcd(a, m)
            pred = (M0 % p != 0 and (m % 3 != 0 or a % 3 == 2) and p < lpf(g)
                    and gcd(a + p + 1, m) == 1)
            if wrong and (p, a) == (11, 0) and m == 13:
                pred = not pred
            assert ((p, a, w) in ins) == pred, ("criterion", m, p, a, pred)
        rows.append((m, len(fam), len(ins)))
        print("m=%d M0=%d family=%d in_P4_M0=%d" % (m, M0, len(fam), len(ins)))
    assert rows[0] == (7, 1, 0) and rows[3] == (13, 2, 1)
    print("windows=%d in_P4_M0=%d" % (total, inside))
    print("T-0064: all assertions passed")


if __name__ == "__main__":
    main()
