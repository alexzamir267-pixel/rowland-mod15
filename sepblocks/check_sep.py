#!/usr/bin/env python3
"""Separated repeated blocks W, q, W at the start of a Rowland-type orbit (issue #26, T-0023).

Map: c -> c + lpf(c) - 1 on odd c >= 5.  The labels of a seed c0 are p_i = lpf(c_i).
Question: for every L >= 1, is there a seed c0, a prime q and a prime word W with |W| >= L
such that the labels of c0 begin with W, q, W?

This script checks three things.
  1. search:        least seeds c0 < X (odd, >= 5) whose labels begin with W, q, W, |W| = L,
                    for 1 <= L <= LMAX; asserted for X = 100000 in CI.
  2. construction:  the congruence conditions of the proof in sepblocks/NOTE.md hold for
                    the explicit parameters built for L = 1, 2, 3; for L = 1 the seed c0 is
                    built by the Chinese remainder theorem and the orbit is simulated.
  3. orbit of 5:     factors W, q, W anywhere in the 4,999 certified labels of the orbit from
                    c0 = 5 (certificate_ext.json, verified by families/check_extended.py).
  4. negative control: a wrong word, a wrong q and a seed one class off are all rejected.
Usage:  python3 sepblocks/check_sep.py [X]
"""
import sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def lpf(n):
    if n % 2 == 0:
        return 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return d
        d += 2
    return n


def labels(c0, n):
    out, c = [], c0
    for _ in range(n):
        p = lpf(c)
        out.append(p)
        c += p - 1
    return out


def is_prime(n):
    """Deterministic Miller-Rabin, valid for n < 3.3e24."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
    for p in small:
        if n % p == 0:
            return n == p
    assert n < 3_317_044_064_679_887_385_961_981
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def begins_with_sep(c0, W, q):
    L = len(W)
    return labels(c0, 2 * L + 1) == list(W) + [q] + list(W)


def search(X, LMAX):
    least = {}
    for c0 in range(5, X, 2):
        labs = labels(c0, 2 * LMAX + 1)
        for L in range(1, LMAX + 1):
            if L not in least and labs[L + 1:2 * L + 1] == labs[:L]:
                least[L] = (c0, labs[:L], labs[L])
    return least


def primes_below(n):
    return [p for p in range(2, n) if all(p % d for d in range(2, int(p ** 0.5) + 1))]


def next_prime_in_class(a, mod, lower):
    """Least prime x > lower with x = a (mod mod)."""
    x = lower + 1 + (a - lower - 1) % mod
    while not is_prime(x):
        x += mod
    return x


def build(L):
    """Parameters (B, P, W, q) of the construction in NOTE.md."""
    B = 2 * L + 2                       # every prime r >= B satisfies r > 2L + 1
    P = 1
    for r in primes_below(B):
        P *= r
    W, t = [], 0                        # t = offset t_{j-1} before the j-th letter
    for _ in range(L):
        mod = P
        for w in W:
            mod *= w
        lower = max([B, t + 2] + W)
        w = next_prime_in_class(1, mod, lower)
        W.append(w)
        t += w - 1
    S = t
    mod = P
    for w in W:
        mod *= w
    # q = 1 (mod P) and q = 1 - S (mod w_j) for every j, by CRT
    a = 1
    m = P
    for w in W:
        k = ((1 - S - a) * pow(m, -1, w)) % w
        a, m = a + m * k, m * w
    assert m == mod
    q = next_prime_in_class(a, mod, W[-1])
    return B, P, W, q


def check_conditions(L, B, P, W, q):
    """The hypotheses (i)-(iv) used in NOTE.md."""
    labs = W + [q] + W
    t = [0]
    for x in labs:
        t.append(t[-1] + x - 1)
    S, D = t[L], t[L + 1]
    # (i) labels are primes, = 1 mod P, larger than B; W increasing; q largest
    assert all(is_prime(x) and x % P == 1 and x > B for x in labs)
    assert W == sorted(set(W)) and q > W[-1]
    assert B > 2 * L + 1
    # (ii) D = 0 mod w_j, so the second copy of W sees the same residues
    assert all(D % w == 0 for w in W)
    # (iii) for each j, offsets at later positions with larger label differ from t_{j-1} mod w_j
    for j, w in enumerate(W):
        for i in range(j + 1, L + 1):
            assert (t[i] - t[j]) % w == w - 1
    # (iv) the class of q was admissible: 1 - S is prime to every w_j
    assert all((1 - S) % w != 0 for w in W)
    return t


def crt_seed(L, B, P, W, q):
    """Seed c0 from the CRT recipe of NOTE.md over all primes r <= q."""
    labs = W + [q] + W
    t = check_conditions(L, B, P, W, q)
    a, m = 0, 1
    for r in primes_below(q + 1):
        if r < B:
            res = 1                                     # c0 != 0 mod r; offsets are 0 mod r
        elif r in W:
            res = (-t[W.index(r)]) % r
        elif r == q:
            res = (-t[L]) % r
        else:
            bad = {(-t[k]) % r for k in range(2 * L + 1) if labs[k] > r}
            res = min(x for x in range(r) if x not in bad)
        k = ((res - a) * pow(m, -1, r)) % r
        a, m = a + m * k, m * r
    while a < 5:
        a += m
    return a


def orbit_factors():
    import json
    from pathlib import Path
    data = json.loads((Path(__file__).resolve().parent.parent / "certificate_ext.json").read_text())
    labs, c = [], 5
    for step in data["steps"]:
        p = step if isinstance(step, int) else min(r for r, _ in step)
        assert c % p == 0
        labs.append(p)
        c += p - 1
    n, first = len(labs), {}
    for L in range(1, (n - 1) // 2 + 1):
        for i in range(n - 2 * L):
            if labs[i] == labs[i + L + 1] and labs[i:i + L] == labs[i + L + 1:i + 2 * L + 1]:
                first[L] = i
                break
    return n, first


def main():
    if len(sys.argv) > 2:
        sys.exit("usage: python3 sepblocks/check_sep.py [X]")
    X = int(sys.argv[1]) if len(sys.argv) > 1 else 100_000

    least = search(X, 6)
    if X == 100_000:
        assert least == {
            1: (9, [3], 11),
            2: (9079, [7, 5], 61),
            3: (843, [3, 5, 3], 23),
            4: (61647, [3, 7, 5, 3], 197),
        }, least
    for L, (c0, W, q) in sorted(least.items()):
        assert begins_with_sep(c0, W, q)
        print(f"search L={L} least_seed={c0} W={W} q={q}")

    for L in (1, 2, 3):
        B, P, W, q = build(L)
        check_conditions(L, B, P, W, q)
        print(f"construction L={L} B={B} P={P} W={W} q={q}")
    B, P, W, q = build(1)
    assert (W, q) == ([7], 37)
    c0 = crt_seed(1, B, P, W, q)
    assert c0 % 2 == 1 and begins_with_sep(c0, W, q)
    print(f"construction L=1 seed={c0} labels={labels(c0, 3)}")

    n, first = orbit_factors()
    assert n == 4999 and first == {1: 1, 3: 173}, (n, first)
    print(f"orbit of 5: labels={n} factor W,q,W first index by |W|: {first}")

    # negative controls
    assert not begins_with_sep(843, [3, 5, 5], 23)
    assert not begins_with_sep(843, [3, 5, 3], 29)
    assert not begins_with_sep(c0 + 2, W, q)
    try:
        check_conditions(1, B, P, [7], 43)              # 43 = 1 mod 6 but 43 - 1 + 6 != 0 mod 7
    except AssertionError:
        pass
    else:
        raise AssertionError("negative control accepted")
    print("negative controls rejected")


if __name__ == "__main__":
    main()
