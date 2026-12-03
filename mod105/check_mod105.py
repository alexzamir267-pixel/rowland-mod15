#!/usr/bin/env python3
"""Reproducible check: one-step transitions (c mod M, c' mod M) for c' = c + lpf(c) - 1,
over odd c >= 5 with c mod 3 in {0, 2}.  Default M = 105.

Two independent counts:
  1. theory:  classes sharing a factor with M have one forced edge (lpf is the first prime
     of M dividing the class); classes coprime to M can take any unit r as lpf mod M
     (Dirichlet: pick primes p<q with p = r, q = a*r^-1 mod M, then c = p*q).
  2. sieve:   enumerate actual c up to N with a smallest-prime-factor sieve and collect pairs.
Usage:  python3 check_mod105.py [N]   (the modulus is fixed at 105)
"""
import json
import sys
from math import gcd
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def theory_edges(M):
    ps = [p for p in range(2, M + 1) if M % p == 0 and all(p % d for d in range(2, p))]
    units = [r for r in range(M) if gcd(r, M) == 1]
    edges = set()
    for a in range(M):
        if a % 3 not in (0, 2):
            continue
        shared = [p for p in ps if a % p == 0]
        # c is odd, so 2 never divides c; M is odd here, so parity does not restrict a.
        if shared:
            p = min(shared)
            edges.add((a, (a + p - 1) % M))
        else:
            for r in units:
                edges.add((a, (a + r - 1) % M))
    return edges


def sieve_edges(N, M, target):
    spf = list(range(N + 1))
    i = 2
    while i * i <= N:
        if spf[i] == i:
            for j in range(i * i, N + 1, i):
                if spf[j] == j:
                    spf[j] = i
        i += 1
    seen, first_full = set(), None
    for c in range(5, N + 1, 2):
        if c % 3 == 1:
            continue
        p = spf[c]
        seen.add((c % M, (c + p - 1) % M))
        if first_full is None and len(seen) == len(target):
            first_full = c
    return seen, first_full


def orbit_edges(M):
    data = json.loads((Path(__file__).resolve().parent.parent / "certificate.json").read_text())
    c, seen = 5, set()
    for step in data["steps"]:
        p = step if isinstance(step, int) else min(q for q, _ in step)
        assert c % p == 0
        seen.add((c % M, (c + p - 1) % M))
        c += p - 1
    return seen, len(data["steps"]) + 1


if __name__ == "__main__":
    if len(sys.argv) > 2:
        sys.exit("usage: python3 check_mod105.py [N]  (the modulus is fixed at 105)")
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 600_000
    M = 105
    T = theory_edges(M)
    S, first = sieve_edges(N, M, T)
    O, states = orbit_edges(M)
    assert len(T) == 1198 and S == T and first == 508_247 and O <= T
    assert states == 2866 and len(O) == 688, (states, len(O))
    print(f"edges={len(T)} sieve_first_full={first} orbit_states={states} orbit_edges={len(O)}")
