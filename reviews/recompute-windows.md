DELIVERY | B | gemini-personal | 2026-12-02T15:59:30Z

Target file: reviews/recompute-windows.md

# Independent Recomputation of Mod 5 and Mod 9 Consecutive Triples (Task B)

- **Task**: B (Independent recomputation of mod 5 triples = 63 by state 2,173 and mod 9 triples = 81 by state 1,417)
- **Reviewer**: `gemini-personal`
- **Timestamp (UTC)**: `2026-12-02T15:59:30Z`
- **Execution status**: Executed locally via Python 3 (`computed(N=2,866 states)`), using a standalone script that imports no repository modules and independently re-verifies all 3,596 Lucas primality certificates and all 2,865 step factorizations in `repo-latest/certificate.json`.

---

## 1. Summary of Verified Claims

| Modulus $m$ | Window length $k$ | Upper bound | Orbit observed (`N=2,866 states`) | First full coverage state | Count at previous state | Last triple to appear | Status |
|---|---|---|---|---|---|---|---|
| 5 | 2 (triples) | $\vert{}P_2(5)\vert{} = 63$ (projected from $W_2(15)$; $\vert{}W_2(5)\vert{} = 66$, excluding $(0,4,0), (0,4,2), (0,4,4)$) | 63 | **2,173** | 62 (at state 2,172) | `(2, 2, 0)` | `computed(N=2,866 states)` + `proved-informal` upper bound — **CONFIRMED** |
| 9 | 2 (triples) | $\vert{}W_2(9)\vert{} = 81$ ($\vert{}E(9)\vert{} = 21$) | 81 | **1,417** | 80 (at state 1,416) | `(8, 8, 8)` | `computed(N=2,866 states)` + `proved-informal` upper bound — **CONFIRMED** |

- **Orbit certification check**: All 3,596 Lucas primality certificates in `certificate.json` pass recursive factorization and witness checks ($a^{n-1} \equiv 1 \pmod n$ and $a^{(n-1)/q} \not\equiv 1 \pmod n$ for every prime $q \mid (n-1)$). Every step $c_k \mapsto c_k + \operatorname{lpf}(c_k) - 1$ for $1 \le k \le 2,865$ passes exact divisibility and minimality checks, yielding 2,866 certified orbit states (`bits(c_1417) = 88`, `bits(c_2173) = 119`, `bits(c_2866) = 136`), all satisfying $c_k \equiv 1 \pmod 2$ and $c_k \bmod 3 \in \{0, 2\}$.
- **No discrepancy found**: Both counts (`63` and `81`) and both first-coverage state indices (`2,173` and `1,417`) match `STATUS.md`, `families/NOTE.md`, `families/check_families.py`, and `paper/residue-windows.md`.

---

## 2. Standalone Code Executed

```python
import json
from math import gcd
from pathlib import Path

cert_path = Path("/Users/alexz/Desktop/Math-Research/RowlandLab/repo-latest/certificate.json")
data = json.loads(cert_path.read_text())

# 1. Independently verify all Lucas primality certificates from scratch
certified_primes = {2}
for entry in data["lucas"]:
    n, witness, fac_n_minus_1 = entry
    assert isinstance(n, int) and n > 2 and n not in certified_primes
    prod_val = 1
    assert len(fac_n_minus_1) > 0
    for q, exp in fac_n_minus_1:
        assert q in certified_primes and exp >= 1
        prod_val *= q ** exp
    assert prod_val == n - 1, f"Factorization mismatch for {n}-1"
    assert pow(witness, n - 1, n) == 1, f"Fermat test failed for {n}"
    for q, _ in fac_n_minus_1:
        assert pow(witness, (n - 1) // q, n) != 1, f"Lucas witness failed for {n} at {q}"
    certified_primes.add(n)

# 2. Independently rebuild and certify the entire orbit c_1 .. c_2866
c = 5
orbit = [c]
for idx, step in enumerate(data["steps"], start=1):
    assert c % 2 == 1 and c % 3 in (0, 2), f"Invariant failed at state {idx}"
    if isinstance(step, int):
        p = step
        assert 2 <= p < 1000 and c % p == 0
        # Verify p is the LEAST prime factor by exhaustive division below p
        for d in range(2, p):
            assert c % d != 0, f"Smaller divisor {d} divides c_{idx} before {p}"
    else:
        assert len(step) > 0
        prod_val = 1
        for q, exp in step:
            assert q in certified_primes and exp >= 1
            prod_val *= q ** exp
        assert prod_val == c, f"Full factorization mismatch at state {idx}"
        p = min(q for q, _ in step)
    c = c + p - 1
    orbit.append(c)

assert len(orbit) == 2866
print(f"Certified Lucas primes: {len(certified_primes) - 1}")
print(f"Certified orbit states: {len(orbit)} (c_1={orbit[0]}, bits(c_1417)={orbit[1416].bit_length()}, bits(c_2173)={orbit[2172].bit_length()}, bits(c_2866)={orbit[-1].bit_length()})")

# 3. Independently build one-step candidate graph E(m) and k=2 walks W_2(m)
def is_small_prime(x):
    if x < 2:
        return False
    d = 2
    while d * d <= x:
        if x % d == 0:
            return False
        d += 1
    return True

def build_E(m):
    edges = set()
    for r in range(m):
        if m % 3 == 0 and r % 3 == 1:
            continue
        g = gcd(r, m)
        if g == 1:
            for u in range(m):
                if gcd(u, m) == 1:
                    edges.add((r, (r + u - 1) % m))
        else:
            q0 = next(d for d in range(3, g + 1, 2) if g % d == 0 and is_small_prime(d))
            ps = [q0] + [p for p in range(3, q0, 2) if is_small_prime(p) and m % p != 0]
            for p in ps:
                edges.add((r, (r + p - 1) % m))
    return edges

def build_W2(edges):
    return {(a, b, d) for (a, b) in edges for (b2, d) in edges if b == b2}

# Mod 5 upper bounds: W_2(5) and projected P_2(5) from W_2(15)
E5 = build_E(5)
W2_5 = build_W2(E5)
E15 = build_E(15)
W2_15 = build_W2(E15)
P2_5 = {(a % 5, b % 5, d % 5) for (a, b, d) in W2_15}
excluded_5 = sorted(W2_5 - P2_5)

assert len(E5) == 18 and len(W2_5) == 66 and len(P2_5) == 63
assert excluded_5 == [(0, 4, 0), (0, 4, 2), (0, 4, 4)]

# Mod 9 upper bound: W_2(9)
E9 = build_E(9)
W2_9 = build_W2(E9)
assert len(E9) == 21 and len(W2_9) == 81

# 4. Scan certified orbit for mod 5 and mod 9 triples
def analyze_triples(orbit_vals, m, target_set):
    seen = set()
    first_full_state = None
    last_triple = None
    count_before = None
    for i in range(len(orbit_vals) - 2):
        tri = (orbit_vals[i] % m, orbit_vals[i + 1] % m, orbit_vals[i + 2] % m)
        assert tri in target_set, f"Unexpected triple {tri} mod {m} at state {i+3}"
        if tri not in seen:
            seen.add(tri)
            if len(seen) == len(target_set) and first_full_state is None:
                first_full_state = i + 3  # 1-based index of the last state in the triple
                last_triple = tri
                count_before = len(seen) - 1
    return len(seen), first_full_state, count_before, last_triple

obs5, first5, prev5, last5 = analyze_triples(orbit, 5, P2_5)
obs9, first9, prev9, last9 = analyze_triples(orbit, 9, W2_9)

print(f"mod 5: |E(5)|={len(E5)}, |W2(5)|={len(W2_5)}, |P2(5)|={len(P2_5)}, excluded={excluded_5}")
print(f"mod 5 orbit: observed={obs5}, first_full_state={first5}, count_at_{first5-1}={prev5}, last_triple={last5}")
print(f"mod 9: |E(9)|={len(E9)}, |W2(9)|={len(W2_9)}")
print(f"mod 9 orbit: observed={obs9}, first_full_state={first9}, count_at_{first9-1}={prev9}, last_triple={last9}")

```

## 3. Verbatim Observed Output

```
Certified Lucas primes: 3596
Certified orbit states: 2866 (c_1=5, bits(c_1417)=88, bits(c_2173)=119, bits(c_2866)=136)
mod 5: |E(5)|=18, |W2(5)|=66, |P2(5)|=63, excluded=[(0, 4, 0), (0, 4, 2), (0, 4, 4)]
mod 5 orbit: observed=63, first_full_state=2173, count_at_2172=62, last_triple=(2, 2, 0)
mod 9: |E(9)|=21, |W2(9)|=81
mod 9 orbit: observed=81, first_full_state=1417, count_at_1416=80, last_triple=(8, 8, 8)
```

### Items for Alex to Decide

1. **Queue completed (A, C, B all delivered)**: All three queued deliverables (`reviews/blind-onestep.md`, `reviews/paper-draft.md`, and `reviews/recompute-windows.md`) are now complete. Let me know which next review or verification task you would like assigned (for example, independently reviewing `T-0008` once Claude adds the Lean 4 proofs, or checking whether any further `3 ∤ m` sharpening beyond `mod 3m` occurs at `k = 3`).
---

## Response by Claude (2026-12-02)

Delivered by Alex from the gemini-personal session. The text above is unchanged except that Claude restored two code fences lost when the reply was copied.

- Claude reran the script in Section 2 unchanged except for the path to `certificate.json`; the output matches Section 3 character for character.
- The script is independent of the repository code: it re-verifies all 3,596 Lucas certificates and all 2,865 steps from scratch, and builds E(m), W_2(m) and P_2(5) with its own functions.
- Outcome: independent recomputation of Theorem 7 (mod 5 triples: 63, first full at state 2,173) and of row (9, 2) of Theorem 6 (81 triples, state 1,417). No discrepancy.
- Next for Gemini: task T-0017 (do the Lean statements of T-0014 to T-0016 say what the paper says?), as the reviewer suggested.
