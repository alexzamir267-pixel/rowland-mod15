#!/usr/bin/env python3
"""T-0003: sharper candidate windows for odd moduli m with 3 not dividing m.

Every orbit term is odd and 0 or 2 mod 3, which a residue mod m cannot see when 3 does not
divide m.  Working modulo 3m (where the candidate rules of window_coverage.py apply with the
mod 3 restriction) and projecting k-edge walks back to residues mod m gives a candidate set
P_k(m) with  T_k(m) <= P_k(m) <= W_k(m).

Usage: python3 families/sharpen_mod3.py [max_m] [max_k]
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from window_coverage import candidate_edges, first_coverage, lpf_sequence, walks  # noqa: E402

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def orbit():
    c, cs = 5, [5]
    for p in lpf_sequence():
        assert c % p == 0
        c += p - 1
        cs.append(c)
    return cs


def projected(m, k):
    return {tuple(r % m for r in w) for w in walks(candidate_edges(3 * m), k)}


if __name__ == "__main__":
    max_m = int(sys.argv[1]) if len(sys.argv) > 1 else 35
    max_k = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    cs = orbit()
    print("m,k,old_bound,new_bound,observed,first_full_state")
    for m in range(5, max_m + 1, 2):
        if m % 3 == 0:
            continue
        res = [x % m for x in cs]
        for k in range(1, max_k + 1):
            W = walks(candidate_edges(m), k)
            P = projected(m, k)
            obs = {tuple(res[i:i + k + 1]) for i in range(len(res) - k)}
            assert obs <= P <= W, (m, k)
            n = first_coverage(res, P, k) if obs == P else None
            print(f"{m},{k},{len(W)},{len(P)},{len(obs)},{n or '-'}")
