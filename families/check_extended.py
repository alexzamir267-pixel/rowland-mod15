#!/usr/bin/env python3
"""Verify the 5,000-state certificate and the extended coverage table."""
import sys
from pathlib import Path

from sharpen_mod3 import projected
from window_coverage import candidate_edges, first_coverage, walks

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from verify import DEFAULT_CERTIFICATE, replay_certificate  # noqa: E402

# (m, k, working modulus): (observed, bound, first full state)
EXPECTED = {
    (17, 1, 17): (262, 262, 4459),
    (33, 1, 33): (214, 214, 3975),
    (39, 1, 39): (304, 305, None),
    (45, 1, 45): (303, 306, None),
    (15, 3, 15): (523, 640, None),
    (105, 1, 105): (863, 1198, None),
    (5, 2, 15): (63, 63, 2173),
    (7, 2, 21): (211, 214, None),
}
MISSING = {
    (39, 1, 39): {(5, 3)},
    (7, 2, 21): {(2, 2, 2), (4, 4, 5), (5, 5, 5)},
}


def check(certificate):
    states = replay_certificate(certificate)
    assert len(states) == 5000, "The table requires exactly 5,000 certified states"
    baseline = replay_certificate(DEFAULT_CERTIFICATE)
    assert len(baseline) == 2866 and states[:len(baseline)] == baseline, "Baseline prefix mismatch"
    print("m,k,working_modulus,observed,bound,first_full_state")
    for (m, k, working_modulus), expected in EXPECTED.items():
        key = (m, k, working_modulus)
        bound = walks(candidate_edges(m), k)
        if working_modulus != m:
            assert working_modulus == 3 * m, key
            sharper_bound = projected(m, k)
            assert sharper_bound <= bound, key
            bound = sharper_bound
        residues = [state % m for state in states]
        observed = {tuple(residues[i:i + k + 1]) for i in range(len(residues) - k)}
        assert observed <= bound, key
        first = first_coverage(residues, bound, k)
        assert (len(observed), len(bound), first) == expected, key
        if key in MISSING:
            assert bound - observed == MISSING[key], key
        print(f"{m},{k},{working_modulus},{len(observed)},{len(bound)},{first or '-'}")


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("Usage: python3 families/check_extended.py [certificate]")
    certificate = Path(sys.argv[1]) if len(sys.argv) == 2 else ROOT / "certificate_ext.json"
    check(certificate)
