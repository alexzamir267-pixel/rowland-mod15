#!/usr/bin/env python3
"""T-0034: windows realised by admissible integers versus the projected bound.

A_k(m) is the set of windows (c_0 mod m, ..., c_k mod m) with c_0 admissible
(odd, >= 5, c_0 mod 3 != 1) and c_(j+1) = c_j + lpf(c_j) - 1.  Orbit windows
lie in A_k(m), and A_k(m) lies in P_k^M(m) for every M with m | M, M/m odd.

This script
  1. builds E(M) from the definition and the projections P_k^M(m);
  2. runs a symbolic search over lpf sequences (explicit small primes, or a
     generic prime > all small primes in a unit class mod L) that proposes,
     for each window, a starting residue and a class sequence;
  3. turns each proposal into a concrete integer c by the Chinese remainder
     theorem and verifies the window of c DIRECTLY (lpf by trial division);
  4. asserts that the verified windows exhaust P_k^M(m), so A_k(m) = P_k^M(m).
Only step 3 and the projection are trusted; the search is a witness generator.
Standard library only.  Run with assertions on.
"""
import sys
from math import gcd

# (m, M, K, sizes of P_k^M(m) for k = 1..K)
CASES = [
    (5, 15, 6, [18, 63, 221, 775, 2718, 9530]),
    (7, 105, 5, [39, 214, 1175, 6447, 35377]),
    (15, 105, 4, [38, 157, 640, 2635]),
]
# least admissible c realising the three triples of P_2(7) not seen in the
# 5,000-state prefix (Computation 9)
LEAST_72 = {(2, 2, 2): 18923, (4, 4, 5): 47429, (5, 5, 5): 61619}


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\0\0"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if s[i]]


PRIMES = primes_upto(50000)


def edges(M):
    """E(M) of Section 2, from the definition."""
    out = {}
    for r in range(M):
        if M % 3 == 0 and r % 3 == 1:
            continue
        g = gcd(r, M)
        if g == 1:
            out[r] = {(r + u - 1) % M for u in range(M) if gcd(u, M) == 1}
        else:
            q0 = next(p for p in PRIMES if g % p == 0)
            ps = [q0] + [p for p in PRIMES if 3 <= p < q0 and M % p]
            out[r] = {(r + p - 1) % M for p in ps}
    return out


def projections(m, M, K):
    e = edges(M)
    cur = {}
    for v in e:
        cur.setdefault((v % m,), set()).add(v)
    res = []
    for _ in range(K):
        nxt = {}
        for t, ends in cur.items():
            for v in ends:
                for w in e[v]:
                    nxt.setdefault(t + (w % m,), set()).add(w)
        cur = nxt
        res.append(set(cur))
    return res


def rot(mask, q, d):
    d %= q
    return ((mask << d) | (mask >> (q - d))) & ((1 << q) - 1)


def search(m, K):
    """Symbolic search; masks hold the allowed residues of the current value."""
    small = [q for q in range(2, max(K + 1, m, 5) + 1)
             if is_prime(q) and (q <= max(K + 1, 5) or m % q == 0)]
    L = 1
    for q in small + [m]:
        L = L * q // gcd(L, q)
    choices = [("p", q) for q in small if q > 2] + [("g", u) for u in range(L) if gcd(u, L) == 1]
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
            layer[((r0,), tuple(ms))] = None
    hist = [layer]
    for _ in range(K):
        nxt = {}
        for st in layer:
            w, ms = st
            for kind, v in choices:
                nm = []
                for i, q in enumerate(small):
                    mk = ms[i]
                    if kind == "p" and q == v:
                        mk &= 1
                    elif kind == "g" or q < v:
                        mk &= ~1
                    if not mk:
                        break
                    nm.append(rot(mk, q, v - 1))
                else:
                    key = (w + ((w[-1] + v - 1) % m,), tuple(nm))
                    if key not in nxt:
                        nxt[key] = (st, (kind, v))
        layer = nxt
        hist.append(layer)
    return hist, small, L


def proposal(hist, k, key):
    seq = []
    for j in range(k, 0, -1):
        key, c = hist[j][key]
        seq.append(c)
    return key[0][0], seq[::-1]


def materialise(m, small, L, r0, seq):
    """A concrete admissible c with the proposed lpf pattern, or None."""
    big = max(small)
    used, ps = set(), []
    for kind, v in seq:
        if kind == "p":
            ps.append(v)
        else:
            P = next(p for p in PRIMES if p > big and p % L == v and p not in used)
            used.add(P)
            ps.append(P)
    gi = [j for j, (kind, _) in enumerate(seq) if kind == "g"]
    for attempt in range(60):
        s = [0]
        for p in ps:
            s.append(s[-1] + p - 1)
        c, mod, ok = 0, 1, True
        top = max(ps + [m])
        for q in PRIMES:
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
                ok = False
                break
            a = min(allowed)
            c += mod * (((a - c) * pow(mod, -1, q)) % q)
            mod *= q
        if ok:
            while c < 5:
                c += mod
            return c
        if not gi:
            return None
        j = gi[attempt % len(gi)]
        P = next(p for p in PRIMES if p > ps[j] and p % L == seq[j][1] and p not in used)
        used.add(P)
        ps[j] = P
    return None


def lpf(n):
    """Least prime factor by trial division (n odd >= 3)."""
    d = 3
    while d * d <= n:
        if n % d == 0:
            return d
        d += 2
    return n


def window_of(c, m, k, lpf_bound=None):
    """Residues of c, c', ..., c^(k) mod m, computing each lpf by trial division."""
    assert c >= 5 and c % 2 == 1 and c % 3 != 1, "c must be admissible"
    out = [c % m]
    for _ in range(k):
        d = 3
        while c % d:
            d += 2
            assert lpf_bound is None or d <= lpf_bound, "lpf above the witness bound"
        c = c + d - 1
        out.append(c % m)
    return tuple(out)


def self_test():
    assert window_of(5, 7, 4) == (5, 2, 4, 0, 2)  # 5, 9, 11, 21, 23
    assert window_of(18923, 7, 2) == (2, 2, 2)
    try:
        window_of(7, 7, 1)  # 7 = 1 (mod 3): not admissible
    except AssertionError:
        pass
    else:
        raise AssertionError("admissibility not enforced")


def main(wrong=False):
    self_test()
    for w, c in LEAST_72.items():
        assert window_of(c, 7, 2) == w
        assert all(window_of(x, 7, 2) != w for x in range(5, c, 2) if x % 3 != 1), w
    print("T-0034: least admissible witnesses of the three missing P_2(7) triples:", LEAST_72)
    for m, M, K, sizes in CASES:
        P = projections(m, M, K)
        assert [len(x) for x in P] == sizes, (m, M, [len(x) for x in P])
        if m == 15:
            assert projections(15, 15, K) == P, "W_k(15) should equal P_k^105(15)"
        hist, small, L = search(m, K)
        for k in range(1, K + 1):
            first = {}
            for key in hist[k]:
                first.setdefault(key[0], key)
            verified = set()
            digits = 0
            for w, key in first.items():
                r0, seq = proposal(hist, k, key)
                c = materialise(m, small, L, r0, seq)
                assert c is not None, (m, k, w)
                assert window_of(c, m, k, lpf_bound=60000) == w, (m, k, w)
                verified.add(w)
                digits = max(digits, len(str(c)))
            if wrong and (m, k) == (7, 4):
                verified.add((0, 4, 6, 0, 4))
            assert verified <= P[k - 1], (m, k, "a verified window outside the projected bound")
            assert verified == P[k - 1], (m, k, len(verified), len(P[k - 1]))
            print(f"m={m} M={M} k={k}: A_k(m) = P_k^M(m), {len(verified)} windows, "
                  f"largest witness {digits} digits")
    print("T-0034: all assertions passed")


if __name__ == "__main__":
    main(wrong="--wrong" in sys.argv[1:])
