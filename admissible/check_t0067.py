"""T-0067: the one-vertex cycles behind the Lean theorems family_a_mem and family_g_mem.

The Lean proofs (lean/RowlandMod15/FamilyMem.lean) use a simpler walk than claim 31 of
admissible/NOTE.md: a closed cycle through one vertex r0 of E(M), for every odd M with
m | M, 3 | M and p not dividing M (not only M0 = lcm(15, m)).  Split M = A B with A the
m-part of M (every prime of A divides m) and B prime to m, and take by the Chinese
remainder theorem

  h_{p,a}(m): r0 = a (mod A), r0 = -1 (mod B);  walk r0, r0 + p - 1, r0 + p + 1, r0, r0 + p - 1
  g_{p,a}(m): r0 = a (mod A), r0 = +1 (mod B);  walk r0, r0 + p - 1, r0 - 2,     r0, r0 + p - 1

(all residues mod M).  The hypotheses are those of the sufficiency halves of claims 30 and
25: h: p prime, p >= 5, p = 2 (mod 3), gcd(a, m) >= 2, p < lpf(gcd(a, m)),
gcd(a + p + 1, m) = 1, a = 2 (mod 3) when 3 | m;  g: p prime, p = 1 (mod 3), 3 | m,
a = 2 (mod 3), gcd(a, m) >= 2, p < lpf(gcd(a, m)), gcd(a + p - 1, m) = 1.

For every odd m <= MMAX, every window of both families satisfying these hypotheses, and
several moduli M (M0 = lcm(15, m), 3 M0, m M0, and M0 q for the two least primes q not
dividing M0 and different from p), this script builds the cycle and tests each edge against
the definition of E(M) in Section 2 of paper/residue-windows.md, and checks that the
reduction mod m is the window.  Standard library only; it does not import the other
checkers.  Run with assertions on.  With --mmax=201 it reports 632 windows h, the number
of windows of claim 30 inside P_4^(M0)(m) for odd m <= 201.

  python3 admissible/check_t0067.py           # CI: MMAX = 405 (about 1 s)
  python3 admissible/check_t0067.py --wrong   # negative control, must fail: the condition
                                              # gcd(a + p + 1, m) = 1 dropped (fails at
                                              # h_{11,13}(65))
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


PR = primes_upto(5000)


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


def split(m, M):
    """M = A B, A the m-part of M, B prime to m."""
    A, B = 1, M
    while gcd(B, m) > 1:
        g = gcd(B, m)
        A *= g
        B //= g
    assert A * B == M and gcd(A, B) == 1 and gcd(B, m) == 1
    return A, B


def crt(x, A, y, B):
    r = (x + A * ((y - x) * pow(A, -1, B) % B)) % (A * B) if B > 1 else x % A
    assert r % A == x % A and r % B == y % B
    return r


def cycle(kind, p, m, a, M):
    A, B = split(m, M)
    r0 = crt(a, A, -1 if kind == "h" else 1, B)
    r1 = (r0 + p - 1) % M
    r2 = (r1 + 2) % M if kind == "h" else (r0 - 2) % M
    return [r0, r1, r2, r0, r1]


def window(kind, p, m, a):
    third = (a + p + 1) % m if kind == "h" else (a - 2) % m
    return [a % m, (a + p - 1) % m, third, a % m, (a + p - 1) % m]


def moduli(m, p):
    M0 = lcm(15, m)
    extra = [q for q in PR if q > 2 and q != p and M0 % q][:2]
    return [M0, 3 * M0, m * M0] + [M0 * q for q in extra]


def main():
    wrong = "--wrong" in sys.argv
    mmax = 405
    for arg in sys.argv[1:]:
        if arg.startswith("--mmax="):
            mmax = int(arg.split("=")[1])
    counts = {"h": 0, "g": 0}
    walks = 0
    for m in range(5, mmax + 1, 2):
        for a in range(m):
            g = gcd(a, m)
            if g < 2:
                continue
            l = lpf(g)
            for p in PR:
                if p >= l:
                    break
                if p < 5:
                    continue
                for kind in ("h", "g"):
                    if kind == "h":
                        ok = p % 3 == 2 and (m % 3 or a % 3 == 2)
                        ok = ok and (wrong or gcd(a + p + 1, m) == 1)
                    else:
                        ok = p % 3 == 1 and m % 3 == 0 and a % 3 == 2 and gcd(a + p - 1, m) == 1
                    if not ok:
                        continue
                    if lcm(15, m) % p == 0:
                        continue
                    counts[kind] += 1
                    for M in moduli(m, p):
                        assert M % 2 == 1 and M % m == 0 and M % 3 == 0 and M % p, (m, p, M)
                        w = cycle(kind, p, m, a, M)
                        for i in range(4):
                            assert is_edge(w[i], w[i + 1], M), (kind, p, m, a, M, w, i)
                        assert [r % m for r in w] == window(kind, p, m, a), (kind, p, m, a, M)
                        walks += 1
    print(f"odd m <= {mmax}: {counts['h']} windows h, {counts['g']} windows g, "
          f"{walks} cycles checked edge by edge")
    if mmax == 405 and not wrong:
        assert counts == {"h": 2715, "g": 354}, counts  # the counts of claim 31
    print("T-0067: all assertions passed")


if __name__ == "__main__":
    main()
