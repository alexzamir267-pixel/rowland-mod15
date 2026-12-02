#!/usr/bin/env python3
"""T-0003: sharper candidate windows for odd moduli m with 3 not dividing m.

Every orbit term is odd and 0 or 2 mod 3, which a residue mod m cannot see when 3 does not
divide m.  Working modulo 3m (where the candidate rules of window_coverage.py apply with the
mod 3 restriction) and projecting k-edge walks back to residues mod m gives a candidate set
P_k(m) with  T_k(m) <= P_k(m) <= W_k(m).

Usage: python3 families/sharpen_mod3.py [max_m] [max_k] [--certificate PATH]
"""
from window_coverage import candidate_edges, certified_states, first_coverage, scan_arguments, walks


def projected(m, k):
    return {tuple(r % m for r in w) for w in walks(candidate_edges(3 * m), k)}


if __name__ == "__main__":
    args = scan_arguments(__doc__.splitlines()[0], max_m=35, max_k=2)
    cs = certified_states(args.certificate, args.max_k)
    print("m,k,old_bound,new_bound,observed,first_full_state")
    for m in range(5, args.max_m + 1, 2):
        if m % 3 == 0:
            continue
        res = [x % m for x in cs]
        for k in range(1, args.max_k + 1):
            W = walks(candidate_edges(m), k)
            P = projected(m, k)
            obs = {tuple(res[i:i + k + 1]) for i in range(len(res) - k)}
            assert obs <= P <= W, (m, k)
            n = first_coverage(res, P, k) if obs == P else None
            print(f"{m},{k},{len(W)},{len(P)},{len(obs)},{n or '-'}")
