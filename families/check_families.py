#!/usr/bin/env python3
"""Assert the window-coverage theorems listed in families/NOTE.md. Run with assertions on."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from window_coverage import candidate_edges, first_coverage, lpf_sequence, walks  # noqa: E402

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

# (m, k): (number of candidate windows, first state index at which all appear)
EXPECTED = {
    (3, 1): (3, 14), (3, 2): (5, 54), (3, 3): (8, 135),
    (5, 1): (18, 127), (7, 1): (39, 518),
    (9, 1): (21, 183), (9, 2): (81, 1417),
    (11, 1): (104, 1229), (13, 1): (149, 1729),
    (15, 1): (38, 504), (15, 2): (157, 2866),
    (21, 1): (81, 1229), (27, 1): (171, 2215),
}

c, cs = 5, [5]
for p in lpf_sequence():
    assert c % p == 0
    c += p - 1
    cs.append(c)

for (m, k), (size, first) in EXPECTED.items():
    W = walks(candidate_edges(m), k)
    residues = [x % m for x in cs]
    obs = {tuple(residues[i:i + k + 1]) for i in range(len(residues) - k)}
    assert obs <= W and len(W) == size and obs == W, (m, k)
    assert first_coverage(residues, W, k) == first, (m, k)
# T-0003: for 3 not dividing m, the bound projected from modulus 3m (see sharpen_mod3.py)
from sharpen_mod3 import projected  # noqa: E402

SHARPENED = {(5, 2): (63, 2173)}
for (m, k), (size, first) in SHARPENED.items():
    P = projected(m, k)
    residues = [x % m for x in cs]
    obs = {tuple(residues[i:i + k + 1]) for i in range(len(residues) - k)}
    assert len(P) == size and obs == P, (m, k)
    assert first_coverage(residues, P, k) == first, (m, k)
# Rows not yet closed on the 2,866-state prefix (quoted in STATUS.md and paper/residue-windows.md):
# (m, k): (size of the bound, observed windows); "P" uses the projected bound of sharpen_mod3.py.
OPEN = {
    (15, 3, "W"): (640, 465), (33, 1, "W"): (214, 211), (39, 1, "W"): (305, 292),
    (45, 1, "W"): (306, 290), (7, 2, "P"): (214, 198),
}
for (m, k, kind), (size, seen) in OPEN.items():
    B = walks(candidate_edges(m), k) if kind == "W" else projected(m, k)
    residues = [x % m for x in cs]
    obs = {tuple(residues[i:i + k + 1]) for i in range(len(residues) - k)}
    assert obs < B and (len(B), len(obs)) == (size, seen), (m, k, len(B), len(obs))
print(f"window theorems verified: {len(EXPECTED) + len(SHARPENED)}; open rows checked: {len(OPEN)}")
