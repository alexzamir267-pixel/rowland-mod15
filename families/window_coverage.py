#!/usr/bin/env python3
"""Window coverage of the Rowland shortcut orbit modulo m.

Orbit: c_1 = 5, c_{k+1} = c_k + lpf(c_k) - 1 (OEIS A190894).
The least prime factors are read from ../certificate.json, which ../verify.py certifies.

For an odd modulus m, define the candidate edge set E(m) of pairs (r, r') of residues
mod m that one step can produce, using only facts that hold on the orbit:
  * every term c is odd and c mod 3 is 0 or 2 (proved in the mod 15 note);
  * p = lpf(c) is an odd prime; if a prime q divides both m and c then p <= q;
    a prime dividing m but not r cannot divide c.
For a residue r (with r mod 3 != 1 when 3 | m), let q0 be the least prime factor of
gcd(r, m) (infinite if gcd = 1).  The possible p are:
  * q0 itself, and every prime 3 <= p < q0 not dividing m (their residue is p mod m),
  * if q0 is infinite: every residue u coprime to m (all are realised by large primes);
    p = 3 is also possible when 3 does not divide m.
Additionally, when 3 | m and r = 0 mod 3, p = 3 is forced (q0 = 3).
Then E(m) = {(r, (r + p - 1) mod m)} and W_k(m) = walks with k edges in E(m).
Every k-edge window of the orbit lies in W_k(m) (upper bound).  This script finds the
moduli and window lengths for which the certified prefix already exhibits every walk,
which proves equality and gives the first-coverage index.

Usage: python3 families/window_coverage.py [max_m] [max_k] [--certificate PATH]
"""
import argparse
import json
import sys
from math import gcd
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


DEFAULT_CERTIFICATE = Path(__file__).resolve().parents[1] / "certificate.json"


def lpf_sequence(certificate=DEFAULT_CERTIFICATE):
    data = json.loads(Path(certificate).read_text())
    out = []
    for step in data["steps"]:
        out.append(step if isinstance(step, int) else min(p for p, _ in step))
    return out


def primes_upto(n):
    return [p for p in range(2, n + 1) if all(p % d for d in range(2, int(p ** 0.5) + 1))]


def candidate_edges(m):
    mprimes = [q for q in primes_upto(m) if m % q == 0]
    edges = set()
    for r in range(m):
        if m % 3 == 0 and r % 3 == 1:
            continue
        shared = [q for q in mprimes if r % q == 0]
        if shared:
            q0 = min(shared)
            ps = [q0] + [p for p in primes_upto(q0 - 1) if p >= 3 and m % p]
            targets = {(r + p - 1) % m for p in ps}
        else:
            targets = {(r + u - 1) % m for u in range(m) if gcd(u, m) == 1}
        edges.update((r, t) for t in targets)
    return edges


def walks(edges, k):
    assert k >= 1
    successors = {}
    for source, target in edges:
        successors.setdefault(source, set()).add(target)
    out = set(edges)
    for _ in range(k - 1):
        out = {w + (t,) for w in out for t in successors.get(w[-1], ())}
    return out


def first_coverage(residues, target, k):
    seen = set()
    for i in range(len(residues) - k):
        seen.add(tuple(residues[i:i + k + 1]))
        if len(seen) == len(target):
            return i + k + 1  # number of states (1-based term index of the last state)
    return None


def scan_arguments(description, max_m, max_k):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("max_m", nargs="?", type=int, default=max_m)
    parser.add_argument("max_k", nargs="?", type=int, default=max_k)
    parser.add_argument("--certificate", type=Path, default=DEFAULT_CERTIFICATE)
    args = parser.parse_args()
    if args.max_m < 3 or args.max_k < 1:
        parser.error("max_m must be at least 3 and max_k must be positive")
    return args


def certified_states(certificate, max_k):
    sys.path.insert(0, str(DEFAULT_CERTIFICATE.parent))
    from verify import replay_certificate

    states = replay_certificate(certificate)
    assert len(states) > max_k, "The certificate is too short for the requested windows"
    return states


if __name__ == "__main__":
    args = scan_arguments(__doc__.splitlines()[0], max_m=45, max_k=3)
    cs = certified_states(args.certificate, args.max_k)
    print(f"certified prefix: {len(cs)} states")
    print("m,k,candidate_windows,observed,first_full_coverage_state")
    for m in range(3, args.max_m + 1, 2):
        E = candidate_edges(m)
        residues = [x % m for x in cs]
        for k in range(1, args.max_k + 1):
            W = walks(E, k)
            obs = {tuple(residues[i:i + k + 1]) for i in range(len(residues) - k)}
            assert obs <= W, (m, k, sorted(obs - W)[:5])
            n = first_coverage(residues, W, k) if obs == W else None
            print(f"{m},{k},{len(W)},{len(obs)},{n if n else '-'}")
