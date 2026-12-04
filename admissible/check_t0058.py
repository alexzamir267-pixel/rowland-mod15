"""T-0058: a second family of excluded length-4 windows (admissible/NOTE.md, claims 24, 25).

For odd m with 3 | m, a prime p >= 7 with p = 1 (mod 3), and a residue a mod m
with a = 2 (mod 3), gcd(a, m) > 1 and every prime factor of gcd(a, m) larger
than p, let

    g_{p,a}(m) = (a, a + p - 1, a - 2, a, a + p - 1) mod m.

Claim 24 [proved-informal]: no admissible integer has this window.
Claim 25 [computed]: for every odd m <= MMAX with 3 | m, each such window that
lies in P_4^(M0)(m), M0 = lcm(15, m), is removed by the projection from M0 * p
and by none of the projections M0 * r tried, r another prime below m that does
not divide M0.  A window of the family lies in P_4^(M0)(m) if and only if p
does not divide m and gcd(a + p - 1, m) = 1 (necessity proved-informal in the
NOTE; sufficiency computed here).  For m <= 99 every window of the family lies
in P_4^(M0)(m); the first exceptions are m = 165, 195, 231, 255.

The script also checks claim 24 by brute force on the admissible c <= CMAX for
the smallest moduli (no c realises a window of the family), and on m = 33 checks
that this family gives exactly the one window excluded by check_t0038.py.
Standard library only; it does not import the other checkers.  Run with
assertions on.

  python3 admissible/check_t0058.py            # CI: m <= 99 (about a minute)
  python3 admissible/check_t0058.py --mmax=N   # larger range
  python3 admissible/check_t0058.py --wrong    # negative control, must fail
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


PR = primes_upto(5000)


def lpf_small(n):
    for p in PR:
        if p * p > n:
            return n
        if n % p == 0:
            return p
    raise AssertionError("n too large")


def succ_fn(M):
    """Successor function of E(M), from the definition (vertices r != 1 mod 3 when 3 | M)."""
    units = [u for u in range(M) if gcd(u, M) == 1]
    odd_primes = [p for p in PR if p % 2 == 1]
    cache = {}

    def succ(r):
        if r in cache:
            return cache[r]
        g = gcd(r, M)
        if g == 1:
            out = {(r + u - 1) % M for u in units}
        else:
            q0 = lpf_small(g)
            ps = [q0] + [p for p in odd_primes if p < q0 and M % p != 0]
            out = {(r + p - 1) % M for p in ps}
        if M % 3 == 0:
            out = {s for s in out if s % 3 != 1}
        cache[r] = out
        return out

    return succ


def in_proj(window, m, M, succ):
    """Is the window in P_k^M(m)?  Layer-by-layer reachable residues mod M."""
    assert M % m == 0 and (M // m) % 2 == 1
    layer = {r for r in range(window[0] % m, M, m) if not (M % 3 == 0 and r % 3 == 1)}
    for t in window[1:]:
        nxt = set()
        for r in layer:
            nxt |= {s for s in succ(r) if s % m == t}
        layer = nxt
        if not layer:
            return False
    return True


def family_g(m):
    """[(p, a, window)] for the family of claim 24 (3 | m)."""
    out = []
    for p in PR:
        if p >= m:
            break
        if p < 7 or p % 3 != 1:
            continue
        for a in range(m):
            g = gcd(a, m)
            if a % 3 != 2 or g == 1 or lpf_small(g) <= p:
                continue
            w = (a, (a + p - 1) % m, (a - 2) % m, a, (a + p - 1) % m)
            out.append((p, a, w))
    return out


def realised_windows(m, cmax, k=4):
    """Length-k windows mod m of the admissible c <= cmax (odd, c >= 5, c != 1 mod 3)."""
    seen = set()
    for c in range(5, cmax + 1, 2):
        if c % 3 == 1:
            continue
        s = [c]
        for _ in range(k):
            x = s[-1]
            s.append(x + lpf_trial(x) - 1)
        seen.add(tuple(x % m for x in s))
    return seen


def lpf_trial(n):
    if n % 2 == 0:
        return 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return d
        d += 2
    return n


def main():
    args = sys.argv[1:]
    mmax = 99
    for a in args:
        if a.startswith("--mmax="):
            mmax = int(a[7:])
    wrong = "--wrong" in args

    # the m = 33 instance found by check_t0038.py --k4 --m=33
    fam33 = family_g(33)
    assert [w for _, _, w in fam33] == [(11, 17, 9, 11, 17)], fam33
    # a family window must not be confused with the Proposition 7e shape
    assert fam33[0][0] == 7

    total = kept = 0
    outside = []
    for m in range(9, mmax + 1, 6):  # odd multiples of 3
        fam = family_g(m)
        if not fam:
            continue
        M0 = m * 15 // gcd(m, 15)
        s0 = succ_fn(M0)
        for p, a, w in fam:
            total += 1
            inside = in_proj(w, m, M0, s0)
            crit = m % p != 0 and gcd(a + p - 1, m) == 1
            assert inside == crit, (m, p, a, w, inside, "criterion of claim 25 fails")
            if not inside:
                outside.append((m, p, a))
                continue
            kept += 1
            assert not in_proj(w, m, M0 * p, succ_fn(M0 * p)), (m, p, a, "not removed by M0 * p")
            others = [r for r in PR if 5 < r < m and r != p and M0 % r != 0]
            for r in others[:3 if mmax > 99 else 6]:
                assert in_proj(w, m, M0 * r, succ_fn(M0 * r)), (m, p, a, r, "removed by another prime")
        print(f"m={m}: {len(fam)} windows of the family; in P_4^(M0)(m): "
              f"{sum(1 for x in fam if (m, x[0], x[1]) not in outside)}; e.g. {fam[0][2]} (p = {fam[0][0]})", flush=True)

    # brute force on the admissible c <= 2 * 10^5 for m = 33, 39, 51
    for m in (33, 39, 51):
        seen = realised_windows(m, 200000)
        famw = {w for _, _, w in family_g(m)}
        if wrong:
            famw.add(next(iter(seen)))  # a realised window: the check below must fail
        assert not (seen & famw), (m, sorted(seen & famw)[:3])
        print(f"m={m}: {len(seen)} distinct length-4 windows of admissible c <= 200000, none in the family",
              flush=True)

    expected = {99: (18, 18)}
    if mmax in expected:
        assert (total, kept) == expected[mmax], (total, kept)
    print(f"family windows checked: {total}; in P_4^(M0)(m) and removed only by M0 * p: {kept}")
    print(f"family windows not in P_4^(M0)(m) (m, p, a): {outside}")
    print("T-0058: all assertions passed")


if __name__ == "__main__":
    main()
