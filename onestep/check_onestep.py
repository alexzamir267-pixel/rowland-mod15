#!/usr/bin/env python3
"""T-0006: the candidate edge set E(m) is exactly the one-step set over admissible integers.

An integer c >= 5 is admissible when c is odd and c mod 3 is 0 or 2 (every orbit term is).
For an odd modulus m let E(m) be the candidate edge set of families/window_coverage.py.
NOTE.md proves (informally) that the pairs (c mod m, (c + lpf(c) - 1) mod m) over all
admissible c are exactly E(m).  This checker confirms that, for every odd m in 3..105,
admissible c <= N_m already realise every edge of E(m), never produce an edge outside E(m),
and that N_m (listed below) is the least such bound.

Standard library only.  Run with assertions on; about 10 s.
"""
import sys
from array import array
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "families"))
from window_coverage import candidate_edges  # noqa: E402

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

# m: (|E(m)|, N_m = least bound such that admissible c <= N_m realise all of E(m))
EXPECTED = {
    3: (3, 77), 5: (18, 893), 7: (39, 2813), 9: (21, 1007), 11: (104, 9761),
    13: (149, 28943), 15: (38, 2291), 17: (262, 37469), 19: (331, 72389),
    21: (81, 9179), 23: (492, 71219), 25: (410, 70247), 27: (171, 29321),
    29: (793, 280151), 31: (910, 221189), 33: (214, 63893), 35: (598, 128759),
    37: (1307, 539453), 39: (305, 98093), 41: (1612, 456497), 43: (1777, 880163),
    45: (306, 72311), 47: (2130, 1987253), 49: (1785, 915209), 51: (534, 98237),
    53: (2719, 1318649), 55: (1634, 452477), 57: (673, 363287), 59: (3380, 1974809),
    61: (3617, 3757001), 63: (675, 321899), 65: (2346, 887309), 67: (4374, 3836873),
    69: (998, 598271), 71: (4919, 2981051), 73: (5204, 4918157), 75: (830, 249929),
    77: (3651, 1949159), 79: (6105, 6467057), 81: (1485, 1293353), 83: (6746, 6765989),
    85: (4150, 2761469), 87: (1605, 1027517), 89: (7767, 8305559), 91: (5247, 4930241),
    93: (1840, 1224647), 95: (5246, 3654239), 97: (9240, 12358457), 99: (1842, 913313),
    101: (10025, 16543607), 103: (10430, 12675779), 105: (1198, 508247),
}


def odd_lpf_sieve(n):
    """lpf[c] for odd composite c <= n (0 marks an odd prime)."""
    lpf = array("H", bytes(2 * (n + 1)))
    i = 3
    while i * i <= n:
        if lpf[i] == 0:
            for j in range(i * i, n + 1, 2 * i):
                if lpf[j] == 0:
                    lpf[j] = i
        i += 2
    return lpf


def first_full(m, edges, lpf, n):
    seen = set()
    for c in range(5, n + 1, 2):
        if c % 3 == 1:
            continue
        p = lpf[c] or c
        e = (c % m, (c + p - 1) % m)
        if e not in seen:
            assert e in edges, ("edge outside E(m)", m, c)
            seen.add(e)
            if len(seen) == len(edges):
                return c
    return None


def main():
    assert sorted(EXPECTED) == list(range(3, 106, 2))
    n = max(b for _, b in EXPECTED.values())
    lpf = odd_lpf_sieve(n)
    # spot checks of the sieve against trial division
    for c in (9, 15, 25, 77, 893, 2813, 1007, 9761, 508247, n):
        if c % 2:
            d = next(d for d in range(3, c + 1, 2) if c % d == 0)
            assert (lpf[c] or c) == d, c
    for m, (size, bound) in EXPECTED.items():
        edges = candidate_edges(m)
        assert len(edges) == size, (m, len(edges))
        assert first_full(m, edges, lpf, n) == bound, m
    assert EXPECTED[105] == (1198, 508247)  # agrees with mod105/check_mod105.py (T-0001)
    print(f"onestep exact for odd m <= 105: moduli={len(EXPECTED)} max_bound={n}")


if __name__ == "__main__":
    main()
