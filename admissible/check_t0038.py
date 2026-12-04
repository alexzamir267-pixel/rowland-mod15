#!/usr/bin/env python3
"""T-0038: A_k(m) against the projected bounds for odd m from 5 to 35, k <= 3.

A_k(m) is the set of windows (c_0 mod m, ..., c_k mod m) of admissible c_0
(odd, >= 5, c_0 mod 3 != 1) under c -> c + lpf(c) - 1 (admissible/NOTE.md).
For every M with m | M and M / m odd, A_k(m) is contained in P_k^M(m), and
P_k^M(m) is contained in P_k^(M0)(m) when M0 | M and M / M0 is odd
(`edge_proj`, T-0021).  Here M0 = lcm(15, m).

For each window w of P_k^(M0)(m) this script either
  * builds an integer c by the Chinese remainder theorem and recomputes the
    window of c DIRECTLY (each lpf by trial division), so w is in A_k(m); or
  * proves that w is not in A_k(m) by an exact finite test: if c realises w,
    each step j uses a prime p_j = c_j' - c_j + 1, which is either a prime
    <= m congruent to d_j = r_(j+1) - r_j + 1 (mod m) or a prime > m in the
    unit class d_j; for every prime q <= m the residues c mod q and p_j mod q
    must then satisfy "q | c_j iff p_j = q" and "q does not divide c_j when
    p_j > q".  These conditions are separate for each q, so the test runs a
    small automaton on residues mod q for every lpf pattern.  If no pattern
    passes every q, no admissible integer has the window.
A window that passes the test but gets no witness is reported as unresolved
(the script then fails).  Standard library only; this file does not import
the other checkers.  Run with assertions on.

  python3 admissible/check_t0038.py            # CI: k <= 2 for every m, k = 3 for m <= 15
  python3 admissible/check_t0038.py --full     # k <= 3 for every odd m in [5, 35] (minutes)
  python3 admissible/check_t0038.py --wrong    # negative control, must fail
  python3 admissible/check_t0038.py --k4 --m=N # k <= 4 for one modulus (T-0042; CI runs m = 5, 7, 9, 15;
                                               # m = 11, 13, 17, 19 take about 1, 3, 13, 32 minutes;
                                               # T-0058: CI runs m = 21; m = 25, 27, 33, 39 see NOTE)
  python3 admissible/check_t0038.py --k5 --m=N # k <= 5 for one modulus (T-0044; CI runs m = 5, 9;
                                               # m = 7 takes about 2 minutes, m = 11, 13 see NOTE)
  python3 admissible/check_t0038.py --k=N --m=N  # k <= N for one modulus (T-0056; CI runs k = 6 for
                                               # m = 5, 9; m = 7 at k = 6 and m = 5, 9 at k = 7 see NOTE)
"""
import sys
from math import gcd

PMAX = 20000


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\0\0"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if s[i]]


PR = primes_upto(PMAX)
PRSET = set(PR)


# ---------------------------------------------------------------- P_k^M(m)

def candidate_edges(M):
    """E(M) of Section 2 of the paper, written again from the definition."""
    out = {}
    for r in range(M):
        if M % 3 == 0 and r % 3 == 1:
            continue
        g = gcd(r, M)
        if g == 1:
            succ = {(r + u - 1) % M for u in range(1, M + 1) if gcd(u, M) == 1}
        else:
            q0 = min(p for p in PR if g % p == 0)
            succ = {(r + q0 - 1) % M}
            succ |= {(r + p - 1) % M for p in PR if 3 <= p < q0 and M % p}
        out[r] = succ
    return out


def projected(m, M, K):
    """[P_1^M(m), ..., P_K^M(m)]: reductions mod m of walks of E(M)."""
    e = candidate_edges(M)
    layer = {}
    for v in e:
        layer.setdefault((v % m,), set()).add(v)
    res = []
    for _ in range(K):
        nxt = {}
        for t, ends in layer.items():
            for v in ends:
                for w in e[v]:
                    nxt.setdefault(t + (w % m,), set()).add(w)
        layer = nxt
        res.append(set(layer))
    return res


# ---------------------------------------------------------------- direct window

def lpf_trial(c, bound):
    d = 3
    while c % d:
        d += 2
        assert d <= bound, "lpf above the witness bound"
    return d


def window_direct(c, m, k, bound):
    """Window of c by trial division (used for small c and in the self test)."""
    assert c >= 5 and c % 2 == 1 and c % 3 != 1, "c must be admissible"
    out = [c % m]
    for _ in range(k):
        c += lpf_trial(c, bound) - 1
        out.append(c % m)
    return tuple(out)


PRIMORIAL_BELOW = {}
_acc = 1
for _p in PR:
    PRIMORIAL_BELOW[_p] = _acc
    _acc *= _p


def window_checked(c, m, ps):
    """Window of c along the claimed lpf sequence ps, each claim checked directly:
    lpf(c_j) = p_j holds iff the prime p_j divides c_j and gcd(c_j, product of the
    primes below p_j) = 1.  p_j is prime because it comes from the sieve."""
    assert c >= 5 and c % 2 == 1 and c % 3 != 1, "c must be admissible"
    out = [c % m]
    for p in ps:
        assert p in PRSET and c % p == 0 and gcd(c, PRIMORIAL_BELOW[p]) == 1, "wrong lpf claim"
        c += p - 1
        out.append(c % m)
    return tuple(out)


# ---------------------------------------------------------------- exact exclusion test

_OPT = {}


def step_options(m, d):
    if (m, d) not in _OPT:
        _OPT[m, d] = _step_options(m, d)
    return _OPT[m, d]


def _step_options(m, d):
    """Least-prime-factor options for a step of class d mod m: a prime p <= m
    with p = d (mod m), and the token 'L' (a prime > m) if d is a unit mod m."""
    opts = [p for p in PR if 3 <= p <= m and (p - d) % m == 0]
    if gcd(d, m) == 1:
        opts.append("L")
    return opts


def pattern_ok_at(q, m, r0, pat, ds):
    """Is there c mod q and, for each large step, p_j mod q, meeting the conditions at q?"""
    if m % q == 0:
        S = {r0 % q}
    else:
        S = set(range(q))
    if q == 3:
        S &= {0, 2}
    for p, d in zip(pat, ds):
        if p == "L" or p > q:
            S.discard(0)
        elif p == q:
            S &= {0}
        if not S:
            return False
        if p != "L":
            S = {(x + p - 1) % q for x in S}
        elif m % q == 0:
            S = {(x + d - 1) % q for x in S}
        else:
            S = {(x + u - 1) % q for x in S for u in range(1, q)}
    return bool(S)


def patterns(m, w):
    ds = [(w[j + 1] - w[j] + 1) % m for j in range(len(w) - 1)]
    pats = [()]
    for d in ds:
        pats = [pt + (o,) for pt in pats for o in step_options(m, d)]
    return ds, pats


def excluded(m, w):
    """True if no lpf pattern passes the conditions at every prime q <= m."""
    ds, pats = patterns(m, w)
    qs = [q for q in PR if 3 <= q <= m]
    for pat in pats:
        if all(pattern_ok_at(q, m, w[0], pat, ds) for q in qs):
            return False
    return True


# ---------------------------------------------------------------- witnesses

def _residue(q, m, r0, ps, s):
    """Least allowed residue of c mod q (None if none) for c = r0 (mod m) with
    lpf sequence ps: q | c_j iff p_j = q, for every j with p_j >= q; c odd and
    c mod 3 != 1.  Here c_j = c + s[j]."""
    forced, forbidden = None, set()
    if q == 2:
        forced = 1
    if q == 3:
        forbidden.add(1)
    if m % q == 0:
        if forced is not None and forced != r0 % q:
            return None
        forced = r0 % q
    for j, p in enumerate(ps):
        v = (-s[j]) % q
        if p == q:
            if forced is not None and forced != v:
                return None
            forced = v
        elif p > q:
            forbidden.add(v)
    if forced is not None:
        return None if forced in forbidden else forced
    a = 0
    while a in forbidden:
        a += 1
    return a if a < q else None


def _sums(ps):
    s = [0]
    for p in ps:
        s.append(s[-1] + p - 1)
    return s


def crt_witness(m, r0, ps):
    """Least c = r0 (mod m), odd, c mod 3 != 1, with c_j divisible by p_j and by
    no smaller prime; None if the conditions clash at some prime."""
    s = _sums(ps)
    top = max(max(ps), m)
    c, mod = r0 % m, m
    for q in PR:
        if q > top:
            break
        a = _residue(q, m, r0, ps, s)
        if a is None:
            return None
        if m % q == 0:
            continue
        c += mod * (((a - c) * pow(mod, -1, q)) % q)
        mod *= q
    while c < 5:
        c += mod
    return c


def feasible(m, r0, ps):
    """The conditions of crt_witness can only clash at 2, 3, at the primes of m,
    at the chosen primes and at the primes q <= len(ps): any other prime q forbids
    at most len(ps) < q residues and forces none.  (T-0044: for k = 5 this adds
    q = 5; before, len(ps) <= 4 was asserted.)"""
    s = _sums(ps)
    small = {q for q in PR if q <= len(ps)}
    for q in {2, 3} | small | set(prime_factors(m)) | set(ps):
        if _residue(q, m, r0, ps, s) is None:
            return False
    return True


def prime_factors(m):
    return [q for q in PR if q <= m and m % q == 0]


def find_witness(m, w, large_by_class):
    """Depth-first search over concrete lpf sequences, with the large primes taken
    from the first T primes of each class for T = 8, 40, 200, 1000; a prefix is
    pruned as soon as its conditions clash.  Returns a directly verified c, or None."""
    ds, pats = patterns(m, w)
    k = len(w) - 1
    # T-0042: search only the lpf patterns that pass the exact test at every
    # prime q <= m; the others cannot give a witness, and exploring them used
    # up the shared budget (m = 11, k = 4 had unresolved windows before this).
    qs = [q for q in PR if 3 <= q <= m]
    pats = [pt for pt in pats if all(pattern_ok_at(q, m, w[0], pt, ds) for q in qs)]
    for T, budget in ((8, 600), (40, 3000), (200, 20000), (1000, 60000)):
        calls = [0]

        def dfs(pat, prefix):
            j = len(prefix)
            if j == k:
                c = crt_witness(m, w[0], prefix)
                assert c is not None, (m, w, prefix)
                got = window_checked(c, m, prefix)
                assert got == w, (m, w, prefix, got)
                return c
            cands = [pat[j]] if pat[j] != "L" else large_by_class[ds[j]][:T]
            for p in cands:
                if calls[0] >= budget:
                    return None
                calls[0] += 1
                if not feasible(m, w[0], prefix + (p,)):
                    continue
                c = dfs(pat, prefix + (p,))
                if c is not None:
                    return c
            return None

        for pat in pats:
            c = dfs(pat, ())
            if c is not None:
                return c
    return None


# ---------------------------------------------------------------- driver

def family_windows(m):
    """(0, p - 1, p + 1, 0, p - 1) mod m for p >= 5, p = 2 (mod 3), m >= p + 2."""
    return {(0, p - 1, p + 1, 0, p - 1) for p in range(5, m - 1) if p % 3 == 2}


def family_g_windows(m):
    """T-0058, NOTE claim 24: (a, a + p - 1, a - 2, a, a + p - 1) mod m for 3 | m, p >= 7 prime,
    p = 1 (mod 3), a = 2 (mod 3), gcd(a, m) > 1 with every prime factor of gcd(a, m) above p."""
    if m % 3:
        return set()
    out = set()
    for p in PR:
        if p >= m:
            break
        if p < 7 or p % 3 != 1:
            continue
        for a in range(m):
            g = gcd(a, m)
            if a % 3 == 2 and g > 1 and min(prime_factors(g)) > p:
                out.add((a, (a + p - 1) % m, (a - 2) % m, a, (a + p - 1) % m))
    return out


def family_a_windows(m):
    """T-0058, NOTE claim 27: Proposition 7e moved to a residue a with gcd(a, m) > 1,
    (a, a + p - 1, a + p + 1, a, a + p - 1) mod m for primes 5 <= p < m with p = 2 (mod 3),
    and a = 2 (mod 3) when 3 | m (otherwise no admissible c has c = a)."""
    out = set()
    for p in PR:
        if p >= m:
            break
        if p < 5 or p % 3 != 2:
            continue
        for a in range(m):
            if gcd(a, m) > 1 and (m % 3 or a % 3 == 2):
                out.add((a, (a + p - 1) % m, (a + p + 1) % m, a, (a + p - 1) % m))
    return out


def explained5(m, P5):
    """T-0044: length-5 windows whose first or last length-4 sub-window is in F(m)."""
    fam = family_windows(m)
    return {w for w in P5 if w[:5] in fam or w[1:] in fam}


def self_test():
    assert window_direct(5, 7, 4, 100) == (5, 2, 4, 0, 2)  # 5, 9, 11, 21, 23
    assert window_direct(18923, 7, 2, 1000) == (2, 2, 2)
    try:
        window_direct(7, 7, 1, 100)
    except AssertionError:
        pass
    else:
        raise AssertionError("admissibility not enforced")
    # Proposition 7c/7e windows are excluded by the exact test
    assert excluded(7, (0, 4, 6, 0, 4)) and excluded(13, (0, 10, 12, 0, 10))
    assert excluded(19, (0, 4, 6, 0, 4))
    # T-0058: the second family (claim 24), m = 33 and 39
    assert family_g_windows(33) == {(11, 17, 9, 11, 17)} and family_g_windows(39) == {(26, 32, 24, 26, 32)}
    assert excluded(33, (11, 17, 9, 11, 17)) and excluded(39, (26, 32, 24, 26, 32))
    assert (26, 36, 38, 26, 36) in family_a_windows(39) and excluded(39, (26, 36, 38, 26, 36))
    assert {(0, 4, 6, 0, 4), (0, 10, 12, 0, 10)} <= family_windows(13) & family_a_windows(13)
    # and a realised window is not
    assert not excluded(7, (5, 2, 4, 0, 2))
    # T-0044: explained length-5 windows (prefix or suffix in Proposition 7e)
    assert explained5(13, {(0, 10, 12, 0, 10, 1), (1, 0, 10, 12, 0, 10), (1, 2, 3, 4, 5, 6)}) == \
        {(0, 10, 12, 0, 10, 1), (1, 0, 10, 12, 0, 10)}
    assert excluded(13, (0, 10, 12, 0, 10, 1)) and excluded(13, (1, 0, 10, 12, 0, 10))


def run(ms, kmax_of, wrong=False):
    total = 0
    summary = []
    for m in ms:
        M0 = 15 * m // gcd(15, m)
        K = kmax_of(m)
        P = projected(m, M0, K)
        large_by_class = {}
        for p in PR:
            if p > m:
                large_by_class.setdefault(p % m, []).append(p)
        for k in range(1, K + 1):
            realised, out, unresolved = {}, set(), []
            for w in P[k - 1]:
                c = find_witness(m, w, large_by_class)
                if c is not None:
                    realised[w] = c
                elif excluded(m, w):
                    out.add(w)
                else:
                    unresolved.append(w)
            if wrong and (m, k) == (7, 2):
                realised[(0, 0, 0)] = None  # 0 -> 0 mod 7 needs lpf = 1 (mod 7) at a multiple of 7
            assert not unresolved, (m, k, unresolved[:5])
            # soundness sample: the exclusion test never rejects a realised window
            for i, w in enumerate(sorted(realised)):
                if i % 50 == 0:
                    assert not excluded(m, w), (m, w)
            assert set(realised) <= P[k - 1], (m, k, "a realised window outside the projected bound")
            assert set(realised) | out == P[k - 1] and not (set(realised) & out)
            big = max(len(str(c)) for c in realised.values())
            summary.append((m, M0, k, len(P[k - 1]), len(realised), sorted(out)))
            if k == 5:
                fam5 = explained5(m, P[4])
                print(f"m={m} k=5: explained windows (a length-4 sub-window in Proposition 7e): "
                      f"{len(fam5)}; excluded windows not explained: {sorted(out - fam5)}", flush=True)
                assert fam5 <= out, (m, "an explained window was not excluded")
            if k == 4:
                fam = family_windows(m) & P[3]
                print(f"m={m} k=4: Proposition 7e windows in P_4^M0(m): {sorted(fam)}; "
                      f"excluded windows outside that family: {sorted(out - fam)}", flush=True)
                assert fam <= out, (m, "a Proposition 7e window was not excluded")
                famg = family_g_windows(m) & P[3]
                print(f"m={m} k=4: claim-24 windows in P_4^M0(m): {sorted(famg)}; "
                      f"excluded windows outside both families: {sorted(out - fam - famg)}", flush=True)
                assert famg <= out, (m, "a claim-24 window was not excluded")
                fama = family_a_windows(m) & P[3]
                print(f"m={m} k=4: claim-27 windows in P_4^M0(m): {sorted(fama)}; "
                      f"excluded windows outside the three families: {sorted(out - fam - famg - fama)}", flush=True)
                assert fama <= out, (m, "a claim-27 window was not excluded")
            total += len(realised)
            print(f"m={m:2d} M0={M0:3d} k={k}: |P|={len(P[k - 1])}, realised {len(realised)}, "
                  f"excluded {len(out)} {sorted(out)[:6]}, largest witness {big} digits", flush=True)
    return summary, total


EXPECTED_CI = {  # (m, k): |P_k^(M0)(m)|, all realised (no exclusions)
    (5, 3): 221, (7, 3): 1175, (9, 3): 306, (11, 3): 9014, (13, 3): 19151, (15, 3): 640,
    (17, 2): 3997, (19, 2): 5720, (21, 2): 505, (23, 2): 10446, (25, 2): 6755,
    (27, 2): 1701, (29, 2): 21556, (31, 2): 26575, (33, 2): 2172, (35, 2): 10316,
}


EXPECTED_K4 = {  # T-0042: m: (|P_4^(M0)(m)|, excluded windows), the latter exactly Proposition 7e
    5: (775, set()), 7: (6447, set()), 9: (1161, set()), 11: (83935, set()),
    13: (217135, {(0, 10, 12, 0, 10)}), 15: (2635, set()),
    17: (930546, {(0, 10, 12, 0, 10)}),
    19: (1708565, {(0, 10, 12, 0, 10), (0, 16, 18, 0, 16)}),
    # T-0058: m = 21, 25, 27 nothing excluded; m = 33 one window of the second family (claim 24)
    21: (19280, set()), 27: (166941, set()),
    33: (222208, {(11, 17, 9, 11, 17)}),
    # m = 39: one window of claim 24 and one of claim 27 (Proposition 7e moved to a = 26)
    39: (551131, {(26, 32, 24, 26, 32), (26, 36, 38, 26, 36)}),
}


EXPECTED_K5 = {  # T-0044: m: (|P_5^(M0)(m)|, excluded windows); no window is excluded for these m
    5: (2718, set()), 7: (35377, set()), 9: (4401, set()), 11: (781582, set()),
}


EXPECTED_K67 = {  # T-0056: (m, k): |P_k^(M0)(m)|; every window realised, none excluded
    (5, 6): 9530, (5, 7): 33414, (7, 6): 194123, (9, 6): 16686, (9, 7): 63261,
}


def main():
    args = sys.argv[1:]
    self_test()
    ms = list(range(5, 37, 2))
    only = [int(a[4:]) for a in args if a.startswith("--m=")]
    if only:
        ms = only
    kk = [int(a[4:]) for a in args if a.startswith("--k=")]
    if kk:
        kmax = lambda m: kk[0]  # noqa: E731
    elif "--k5" in args:
        kmax = lambda m: 5  # noqa: E731
    elif "--k4" in args:
        kmax = lambda m: 4  # noqa: E731
    elif "--full" in args:
        kmax = lambda m: 3  # noqa: E731
    else:
        kmax = lambda m: 3 if m <= 15 else 2  # noqa: E731
    summary, total = run(ms, kmax, wrong="--wrong" in args)
    exp67 = dict(EXPECTED_K67)
    if "--wrong" in args:
        exp67[5, 6] += 1  # T-0056 negative control: --k=6 --m=5 --wrong must fail here
    exp4 = dict(EXPECTED_K4)
    if "--wrong" in args:
        exp4[21] = (19281, set())  # T-0058 negative control: --k4 --m=21 --wrong must fail here
    for m, M0, k, n, r, out in summary:
        if (m, k) in EXPECTED_CI:
            assert n == EXPECTED_CI[m, k] and r == n and not out, (m, k, n, r)
        if k == 4 and m in exp4:
            n4, out4 = exp4[m]
            assert n == n4 and set(out) == out4 and r == n - len(out4), (m, n, r, out)
            assert set(out) <= family_windows(m) | family_g_windows(m) | family_a_windows(m), (
                m, "an exclusion outside the three families")
        if k == 5 and m in EXPECTED_K5:
            n5, out5 = EXPECTED_K5[m]
            assert n == n5 and set(out) == out5 and r == n - len(out5), (m, n, r, out)
        if (m, k) in exp67:
            assert n == exp67[m, k] and r == n and not out, (m, k, n, r, out)
    print(f"{total} windows realised by directly verified admissible integers")
    print("T-0038: all assertions passed")


if __name__ == "__main__":
    main()
