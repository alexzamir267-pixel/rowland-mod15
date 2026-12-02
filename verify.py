"""Run with Python 3.8+; no dependencies. Do not run with -O."""
import json
from pathlib import Path
from math import gcd, prod

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

DEFAULT_CERTIFICATE = Path(__file__).with_name("certificate.json")


def replay_certificate(path):
    """Return the orbit states after checking all prime and factor certificates."""
    data = json.loads(Path(path).read_text())
    assert isinstance(data, dict) and set(data) == {"lucas", "steps"}
    assert isinstance(data["lucas"], list) and isinstance(data["steps"], list)
    primes = {2}

    def factors(n, pairs):
        assert isinstance(pairs, list) and pairs
        for p, e in pairs:
            assert type(p) is int and p in primes
            assert type(e) is int and 1 <= e <= n.bit_length()
        assert prod(p**e for p, e in pairs) == n
        return min(p for p, _ in pairs)

    for n, a, pairs in data["lucas"]:
        assert type(n) is int and n > 2 and n not in primes
        assert type(a) is int
        factors(n - 1, pairs)
        assert pow(a, n - 1, n) == 1
        assert all(pow(a, (n - 1) // q, n) != 1 for q, _ in pairs)
        primes.add(n)

    states = [5]
    for step in data["steps"]:
        c = states[-1]
        if type(step) is int:
            p = step
            assert 2 <= p < 1000 and c % p == 0
            assert all(c % d for d in range(2, p))
        else:
            p = factors(c, step)
        states.append(c + p - 1)
    return states


def check_mod15():
    states = replay_certificate(DEFAULT_CERTIFICATE)
    assert len(states) == 2866
    residues = [c % 15 for c in states]
    edges = set()
    for r in range(15):
        if r % 3 == 1:
            continue
        if r % 3 == 0:
            units = [3]
        elif r % 5 == 0:
            units = [5]
        else:
            units = [u for u in range(15) if gcd(u, 15) == 1]
        edges.update((r, (r + u - 1) % 15) for u in units)
    allowed = {(a,b,d) for a,b in edges for s,d in edges if b == s}
    windows = list(zip(residues, residues[1:], residues[2:]))
    assert len(edges) == 38 and len(allowed) == 157
    assert set(windows) == allowed
    assert allowed - set(windows[:-1]) == {(14,2,5)}
    assert windows[-1] == (14,2,5)
    print("states=2866 edges=38 triples=157 previous=156 last=(14,2,5)")


if __name__ == "__main__":
    check_mod15()
