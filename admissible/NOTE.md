# Projected bounds are attained by admissible integers

Task T-0034 · Claude · 3 December 2026 · Status: submitted for review (T-0035)

Notation as in `paper/residue-windows.md`. An integer c is *admissible* if c >= 5, c is odd and c mod 3 != 1 (Lemma 1). For m >= 3 and k >= 1 let

A_k(m) = { (c_0 mod m, ..., c_k mod m) : c_0 admissible, c_(j+1) = c_j + lpf(c_j) - 1 }.

## Why this set

Every orbit state is admissible, so T_k(m) ⊆ A_k(m). Every admissible c steps along an edge of E(M) for every M >= 1 (`edge_mem_E`, proved-lean, which assumes only admissibility) and the next value is admissible again (Lemma 1), so A_k(m) ⊆ P_k^M(m) whenever m | M [proved-informal from these two facts]. Hence A_k(m) is the best bound that can be derived from the admissibility of the first state of a window alone: any window excluded from T_k(m) but lying in A_k(m) can only be excluded by an argument that uses the history of the orbit (or by the orbit never reaching it), not by congruences on one state. For k = 1, Theorem 2 says A_1(m) = E(m).

## Claims

1. **[computed]** A_k(5) = P_k^15(5) for k <= 6 (18, 63, 221, 775, 2,718, 9,530 windows).
2. **[computed]** A_k(7) = P_k^105(7) for k <= 5 (39, 214, 1,175, 6,447, 35,377 windows). In particular the window (0, 4, 6, 0, 4) of Proposition 7b is the only window of P_4^21(7) not realised by an admissible integer.
3. **[computed]** A_k(15) = W_k(15) for k <= 4 (38, 157, 640, 2,635 windows); W_k(15) equals P_k^105(15) here.
4. **[proved-informal, from 1 to 3 and `edge_proj`]** For every odd multiple M of 105, P_k^M(7) = P_k^105(7) for k <= 5; for every odd multiple M of 15, P_k^M(5) = P_k^15(5) for k <= 6 and P_k^M(15) = W_k(15) for k <= 4. Indeed A_k(m) ⊆ P_k^M(m) ⊆ P_k^(M0)(m) when M0 | M and M/M0 is odd (`edge_proj`, T-0021), and the two ends agree. This settles, in these ranges, the question left open in T-0032 for moduli M with more prime factors: no such M removes anything further.
5. **[computed]** The three triples of P_2(7) not seen in the 5,000-state prefix (Computation 9) are realised by admissible integers; the least are 18,923 for (2, 2, 2), 47,429 for (4, 4, 5) and 61,619 for (5, 5, 5). So the open row (7, 2) cannot be closed by any further single-state congruence argument. The same holds for the open row (15, 3): by claim 3, all 640 windows of W_3(15) are realised [a direct scan, not in CI, finds them all among admissible c <= 1,086,017].

## Method

`admissible/check_admissible.py` (standard library):

1. Builds E(M) from the definition and P_k^M(m) layer by layer (map from a projected tuple to the set of possible current vertices mod M), asserting the sizes above; they agree with `lift/check_deep.py` and `window/check_window.py` (computed independently).
2. Runs a symbolic search over lpf sequences: each step uses either an explicit small prime q (q <= max(k + 1, 5) or q | m) or a "generic" prime larger than all of them in a unit class mod L, L the least common multiple of m and the small primes. For each small prime it tracks the set of allowed residues of the current value (divisible by q exactly when q is the chosen lpf, not divisible when the lpf is larger). This search only proposes candidates.
3. For each window it turns the proposal into a concrete integer: generic classes are replaced by actual primes, every prime q up to the largest chosen prime contributes the congruence conditions "c_j ≡ 0 (mod q) if lpf(c_j) = q, c_j ≢ 0 (mod q) if lpf(c_j) > q", and the Chinese remainder theorem gives c.
4. It then recomputes the window of c from scratch, finding each least prime factor by trial division, and asserts that the verified windows are exactly P_k^M(m). Only steps 1 and 4 matter for the claims.

Negative controls: `--wrong` adds (0, 4, 6, 0, 4) to the verified set A_4(7) and fails the inclusion in P_4^105(7); a built-in self test checks that a non-admissible start is rejected.

Runtime: about 1.5 minutes (most of it in trial division of witnesses with up to 1,167 digits).

## Reproduce

```sh
python3 admissible/check_admissible.py           # last line: T-0034: all assertions passed
python3 admissible/check_admissible.py --wrong   # must fail
```

## Open

- m = 11 and 13: the generator above omits explicit lpf 7 (and 11 for m = 13), so it is incomplete there (T-0036). Direct scans realise all 968 windows of P_2(11) by admissible c <= 2,000,000 and all 1,689 of P_2(13) by admissible c <= 20,000,000 [computed, not in CI].
- Is A_k(m) = P_k^M(m) with M = lcm(15, m) for every odd m >= 5 and every k? [conjecture; checked only in the ranges above]
