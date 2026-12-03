#!/usr/bin/env python3
"""T-0036: A_k(m) = P_k^(15m)(m) for m = 11, 13 and k <= 3.

A_k(m) is the set of windows (c_0 mod m, ..., c_k mod m) of admissible c_0
(odd, >= 5, c_0 mod 3 != 1) under c -> c + lpf(c) - 1 (see admissible/NOTE.md).
Orbit windows lie in A_k(m), and A_k(m) lies in P_k^M(m) when m | M.

The generator of check_admissible.py treats only primes <= max(k + 1, 5) and
the prime factors of m explicitly, so it cannot propose steps with lpf 7 (or
11) for m = 11, 13.  Here every step uses a CONCRETE prime p <= PMAX:
  * the search tracks, for every prime q <= m, the set of residues of the
    current value mod q that are still allowed (a bit mask), and keeps at most
    KEEP states with distinct masks per window;
  * each proposal (start residue and lpf sequence) becomes an integer c by the
    Chinese remainder theorem over all primes up to the largest one used;
  * the window of c is then recomputed DIRECTLY (lpf by trial division) and
    only these directly verified windows count.
The script asserts that the verified windows are exactly P_k^(15m)(m).
Standard library only.  Run with assertions on.
"""
import sys
from math import gcd

sys.path.insert(0, __file__.rsplit("/", 1)[0] if "/" in __file__ else ".")
from check_admissible import projections, primes_upto, window_of, rot  # noqa: E402

CASES = [  # (m, M, K, sizes of P_k^M(m), k = 1..K)
    (11, 165, 3, [104, 968, 9014]),
    (13, 195, 3, [149, 1689, 19151]),
]
# Windows of P_k^M(m) that no admissible integer realises (proved-informal,
# Proposition 7e of the paper: p = 11, m = 13).
EXCLUDED = {(13, 4): {(0, 10, 12, 0, 10)}}
# --k4 also checks that the projection from 2145 = 11 * 195 removes exactly them
SHARPER = {(13, 4): 2145}
CASES_K4 = [  # --k4: outside CI, a few minutes
    (11, 165, 4, [104, 968, 9014, 83935]),
    (13, 195, 4, [149, 1689, 19151, 217135]),
]
PMAX = 2000
KEEP = 64
PR = primes_upto(PMAX)
CHOICES = [p for p in PR if p > 2]


def initial(m, small):
    layer = {}
    for r0 in range(m):
        ms = []
        for q in small:
            mk = (1 << q) - 1
            if q == 2:
                mk = 2
            if q == 3:
                mk &= ~2
            if m % q == 0:
                mk &= 1 << (r0 % q)
            ms.append(mk)
        if all(ms):
            layer[(r0,)] = {tuple(ms): ((r0,), tuple(ms), ())}
    return layer


def step(small, ms, v):
    """Masks after a step with lpf v, or None if some prime q <= m has no residue left."""
    nm = []
    for i, q in enumerate(small):
        mk = ms[i]
        if q == v:
            mk &= 1
        elif q < v:
            mk &= ~1
        if not mk:
            return None
        nm.append(rot(mk, q, v - 1))
    return tuple(nm)


def extend(m, small, layer):
    """Next layer, keeping at most KEEP states with distinct masks per window."""
    nxt = {}
    for states in layer.values():
        for w, ms, seq in states.values():
            for v in CHOICES:
                nm = step(small, ms, v)
                if nm is None:
                    continue
                w2 = w + ((w[-1] + v - 1) % m,)
                lst = nxt.setdefault(w2, {})
                if len(lst) < KEEP and nm not in lst:
                    lst[nm] = (w2, nm, seq + (v,))
    return nxt


def witnesses(m, small, layer, targets):
    """Goal-directed last step: for each target window, a directly verified c."""
    found = {}
    by_res = {}
    for v in CHOICES:
        by_res.setdefault((v - 1) % m, []).append(v)
    for states in layer.values():
        for w, ms, seq in states.values():
            for t in range(m):
                w2 = w + (t,)
                if w2 not in targets or w2 in found:
                    continue
                for v in by_res.get((t - w[-1]) % m, []):
                    if step(small, ms, v) is None:
                        continue
                    c = materialise(m, w[0], seq + (v,))
                    if c is None:
                        continue
                    assert window_of(c, m, len(w2) - 1, lpf_bound=PMAX) == w2, (m, w2)
                    found[w2] = c
                    break
    return found


def materialise(m, r0, ps):
    """Least-residue CRT integer with lpf sequence ps and c = r0 (mod m), or None."""
    s = [0]
    for p in ps:
        s.append(s[-1] + p - 1)
    c, mod = 0, 1
    top = max(list(ps) + [m])
    for q in PR:
        if q > top:
            break
        allowed = set(range(q))
        if q == 2:
            allowed = {1}
        if q == 3:
            allowed.discard(1)
        if m % q == 0:
            allowed &= {r0 % q}
        for j, p in enumerate(ps):
            if p == q:
                allowed &= {(-s[j]) % q}
            elif p > q:
                allowed.discard((-s[j]) % q)
        if not allowed:
            return None
        a = min(allowed)
        c += mod * (((a - c) * pow(mod, -1, q)) % q)
        mod *= q
    while c < 5:
        c += mod
    return c


def family_sanity(N=100000):
    """Proposition 7e on small integers: c = 0, c' = p - 1 (mod m) force
    c'' = p + 1, and the window (0, p - 1, p + 1, 0, p - 1) never occurs."""
    pairs = [(5, 7), (11, 13), (11, 15), (11, 21), (17, 19), (17, 25)]
    hits = 0
    for c in range(5, N, 2):
        if c % 3 == 1:
            continue
        for p, m in pairs:
            if c % m:
                continue
            w = window_of(c, m, 4)
            if w[1] == p - 1:
                assert w[2] == p + 1, (c, p, m)
                assert w[3:] != (0, p - 1), (c, p, m)
                hits += 1
    assert hits > 100, hits
    print(f"Proposition 7e sanity: {hits} starts with c = 0, c' = p - 1 (mod m) up to {N}, none completes the window")


def main(wrong=False, cases=CASES):
    family_sanity()
    for m, M, K, sizes in cases:
        P = projections(m, M, K)
        assert [len(x) for x in P] == sizes, (m, M, [len(x) for x in P])
        small = [q for q in PR if q <= m]
        layer = initial(m, small)
        for k in range(1, K + 1):
            found = witnesses(m, small, layer, P[k - 1])
            verified = set(found)
            if wrong and (m, k) == (11, 2):
                verified.add((0, 0, 0))  # 0 -> 0 mod 11 needs lpf = 1 mod 11 at a multiple of 11
            assert verified <= P[k - 1], (m, k, "a verified window outside the projected bound")
            ex = EXCLUDED.get((m, k), set())
            assert ex <= P[k - 1] and not (ex & verified), (m, k)
            assert verified == P[k - 1] - ex, (m, k, len(verified), len(P[k - 1]))
            if (m, k) in SHARPER:
                Q = projections(m, SHARPER[m, k], k)[k - 1]
                assert Q == verified, (m, k, "projection from", SHARPER[m, k])
                print(f"m={m} k={k}: the projection from {SHARPER[m, k]} equals the verified set")
            digits = max(len(str(c)) for c in found.values())
            print(f"m={m} M={M} k={k}: A_k(m) = P_k^M(m) minus {sorted(ex)}, {len(verified)} windows, "
                  f"largest witness {digits} digits")
            if k < K:
                layer = extend(m, small, layer)
    print("T-0036: all assertions passed")


if __name__ == "__main__":
    main(wrong="--wrong" in sys.argv[1:], cases=CASES_K4 if "--k4" in sys.argv[1:] else CASES)
