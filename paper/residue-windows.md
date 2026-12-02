# Residue windows of the Rowland shortcut orbit for small moduli

Draft for review · Task T-0005 · Claude · 2 December 2026

This draft collects the results in this repository into one note. Every claim carries a label: `proved-lean` (checked by the Lean 4 kernel; `lean/`), `proved-informal` (a proof written in prose, not machine-checked), `computed(N=...)` (an exact finite computation over the stated range), `conjecture`. No result here is claimed to be new; see Section 8.

## 1. Setting

Write lpf(n) for the least prime factor of an integer n ≥ 2. The *Rowland shortcut orbit* is

  c₁ = 5, c_{k+1} = c_k + lpf(c_k) − 1,

the least-prime-factor form [2] of Rowland's prime-generating recurrence [1]; it is OEIS A190894 [3]. Its first terms are 5, 9, 11, 21, 23, 45, 47. We call c_k the k-th *state*; the first 2,866 states are certified (Section 3).

For an odd modulus m and k ≥ 1, a *window* of length k is a (k+1)-tuple (c_i mod m, …, c_{i+k} mod m) of consecutive residues. Let T_k(m) be the set of windows that ever occur on the orbit. The questions are: what is T_k(m), and at which state has every element of T_k(m) appeared?

**Lemma 1 (invariants)** [proved-lean; `lean/RowlandMod15/Basic.lean`, `lemma1`; first in `Rowland-Mod15.pdf`, Section 2]. Every state is odd, and every state is 0 or 2 modulo 3.

*Proof.* c₁ = 5 is odd and ≡ 2 (mod 3). An odd state has an odd least prime factor, so the increment is even. A multiple of 3 advances by 2 and becomes ≡ 2. A state ≡ 2 (mod 3) has least prime factor ≡ 1 or 2 (mod 3) and moves to residue 2 or 0. ∎

An integer c ≥ 5 that is odd with c mod 3 ∈ {0, 2} is called *admissible*.

## 2. The candidate graph E(m)

For a residue r mod m (with r mod 3 ≠ 1 when 3 | m), let g = gcd(r, m).

- If g = 1, the successors of r are r + u − 1 for every unit u mod m.
- If g > 1 and q₀ is the least prime dividing g, the successors are r + p − 1 for p = q₀ and every prime 3 ≤ p < q₀ with p ∤ m.

All sums are reduced mod m. Let E(m) be the resulting set of directed edges and W_k(m) the set of k-edge walks in E(m).

**Theorem 2 (exactness of one step)** [proved-informal; `onestep/NOTE.md`; the inclusion A(m) ⊆ E(m) and its consequence T_k(m) ⊆ W_k(m) are proved-lean for every m ≥ 1: `edge_mem_E` and `window_mem` in `lean/RowlandMod15/General.lean`]. For every odd m ≥ 3, the pairs (c mod m, (c + lpf(c) − 1) mod m) over all admissible c are exactly E(m). Hence T_k(m) ⊆ W_k(m) for all k, and no bound built from single-step facts about one admissible term can be smaller than E(m).

The inclusion uses only Lemma 1 and divisibility; the converse uses the Chinese remainder theorem and Dirichlet's theorem on primes in progressions.

**Computation 3** [computed(N=16,543,607); `onestep/check_onestep.py`]. For each odd m ≤ 105, admissible c ≤ N_m realise every edge of E(m), with N_m least; for example |E(15)| = 38 with N₁₅ = 2,291, |E(105)| = 1,198 with N₁₀₅ = 508,247, and the largest bound is N₁₀₁ = 16,543,607 (|E(101)| = 10,025). The full table of 52 moduli is in `onestep/NOTE.md`.

**Theorem 4 (count modulo 105)** [proved-informal; `mod105/NOTE.md`; proved-lean for the Lean list E(105): 1,198 entries, no repeats (`E105_size` in `lean/RowlandMod15/Distinct.lean`)]. |E(105)| = 46 + 24 × 48 = 1,198: each of the 46 admissible residues sharing a factor with 105 has one successor, and each of the 24 admissible units has 48.

## 3. Method

1. *Upper bound.* By Theorem 2, every orbit window lies in W_k(m). For 3 ∤ m a sharper bound P_k(m) is obtained by forming walks in E(3m), where the mod 3 invariant is visible, and reducing them mod m (Section 5).
2. *Lower bound.* The least prime factors of the first 2,865 states are certified in `certificate.json`: small factors by trial division, large prime factors by Lucas primality certificates (a full factorisation of n − 1 and a witness). `verify.py` replays them and rebuilds the orbit up to state 2,866.
3. *Equality and first coverage.* When every element of the upper bound appears in the certified prefix, the window set is determined. The first-coverage index is the least n such that the windows within states 1…n already exhaust the bound; it is minimal by construction since the checker scans states in order.

## 4. Window theorems

**Theorem 5 (mod 15 triples)** [computed(N=2,866 states) with proved-lean upper bound; `Rowland-Mod15.pdf`, `verify.py`; upper bound `theorem5_upper` in `lean/RowlandMod15/Mod15.lean`]. T₂(15) has 157 elements, all present by state 2,866 and not before; the last triple to appear is (14, 2, 5).

**Theorem 6 (window coverage)** [computed(N=2,866 states) with proved-lean upper bound; `families/check_families.py`; for every row, `window_mem` and the size theorem `row_m_k` in `lean/RowlandMod15/General.lean`]. For each row, T_k(m) = W_k(m), and every window has appeared by the listed state, which is minimal.

| m | k | \|W_k(m)\| | all present by state |
|---|---|---|---|
| 3 | 1 | 3 | 14 |
| 3 | 2 | 5 | 54 |
| 3 | 3 | 8 | 135 |
| 5 | 1 | 18 | 127 |
| 7 | 1 | 39 | 518 |
| 9 | 1 | 21 | 183 |
| 9 | 2 | 81 | 1,417 |
| 11 | 1 | 104 | 1,229 |
| 13 | 1 | 149 | 1,729 |
| 15 | 1 | 38 | 504 |
| 15 | 2 | 157 | 2,866 |
| 21 | 1 | 81 | 1,229 |
| 27 | 1 | 171 | 2,215 |

The row (15, 2) is Theorem 5 recomputed by an independent program.

## 5. Sharpening for moduli prime to 3

**Theorem 7** [proved-lean upper bound (`theorem7_upper`, `T25_size` in `lean/RowlandMod15/General.lean`); computed(N=2,866 states); `families/sharpen_mod3.py`, `families/check_families.py`]. T₂(5) has exactly 63 elements, all present by state 2,173 and not before. Of the 66 walks in W₂(5), the three excluded are (0, 4, 0), (0, 4, 2), (0, 4, 4).

*Proof of the exclusion* [proved-lean; `lean/RowlandMod15/Basic.lean`, `theorem7`: c_k ≡ 0 and c_{k+1} ≡ 4 imply c_{k+2} ≡ 1 (mod 5)]. If c ≡ 0 (mod 5) steps to c' ≡ 4, then lpf(c) = 5, so 3 ∤ c and c ≡ 2 (mod 3) by Lemma 1. Then c' = c + 4 ≡ 0 (mod 3), so lpf(c') = 3 and c'' = c' + 2 ≡ 1 (mod 5). ∎

Theorem 2 shows that this kind of sharpening must use two consecutive steps: one step alone cannot exclude any edge.

**Proposition 7a (projected bound)** [proved-lean: `window_mem_Praw`, `row_5_2_upper`, `row_7_2_upper` in `lean/RowlandMod15/Sharpen.lean`; sizes 63 and 214 proved-lean: `P2_5_size`, `P2_7_size` in `lean/RowlandMod15/Distinct.lean`; also computed in `families/sharpen_mod3.py`]. For every m ≥ 1, every window of length k mod m is the reduction mod m of a walk with k edges in E(3m). The reductions P₂(5) and P₂(7) have 63 and 214 distinct elements, so they bound T₂(5) and T₂(7); the first reproves the upper bound of Theorem 7 without the exclusion argument.

## 6. Modulo 105

**Computation 8** [computed(N=2,866 states); `mod105/check_mod105.py`]. The certified prefix exhibits 688 of the 1,198 edges of E(105).

## 7. Open rows and next steps

Within the certified prefix the following rows are not yet closed [computed(N=2,866 states); asserted in `families/check_families.py` and `mod105/check_mod105.py`]. That windows lie in each bound set is proved-lean (`window_mem`, `row_7_2_upper`). All six bound sizes are proved-lean: 214, 305 and 306 (`E33_size`, `E39_size`, `E45_size`), 1,198 (`E105_size`), 214 for (7, 2) (`P2_7_size`, `row_7_2`) and 640 for (15, 3) (`row_15_3`, `row_15_3_upper`).

| m | k | bound | observed |
|---|---|---|---|
| 33 | 1 | 214 (W) | 211 |
| 39 | 1 | 305 (W) | 292 |
| 45 | 1 | 306 (W) | 290 |
| 7 | 2 | 214 (P) | 198 |
| 15 | 3 | 640 (W) | 465 |
| 105 | 1 | 1,198 (W) | 688 |

W is the bound of Section 2 and P the projected bound of Section 5. By Theorem 2, for k = 1 the bound W₁(m) = E(m) is attained by admissible integers, so each open k = 1 row closes as soon as the orbit realises the missing edges; whether it ever does is not known [conjecture: every k = 1 row above closes]. A longer certified prefix (task T-0002, Codex) is the direct route. Task T-0004 (Gemini) checks the literature for prior statements of such residue patterns.

## 8. Related work and novelty

The recurrence is Rowland's [1] in the shortcut form of Chamizo, Raboso and Ruiz-Cabello [2]; the orbit from 5 is OEIS A190894 [3]. No source stating these window counts or coverage indices was found on 2 December 2026, but the literature check (T-0004) is still open. All arguments are elementary; no novelty is claimed.

1. E. S. Rowland, A natural prime-generating recurrence (2008), arXiv:0710.3217.
2. F. Chamizo, D. Raboso, S. Ruiz-Cabello, On Rowland's sequence, Electron. J. Combin. 18(2) (2011), P10.
3. OEIS Foundation, A190894.

## 9. Reproduce

Python 3.8 or newer, standard library only, assertions on. The Lean proofs need only the Lean toolchain pinned in `lean/lean-toolchain`. Each command below is a CI step in `.github/workflows/verify.yml`.

| Result | Command | Expected output |
|---|---|---|
| Theorem 5 | `python3 verify.py` | `states=2866 edges=38 triples=157 previous=156 last=(14,2,5)` |
| Theorem 4, Computation 8 | `python3 mod105/check_mod105.py` | `edges=1198 sieve_first_full=508247 orbit_states=2866 orbit_edges=688` |
| Theorems 6, 7; Section 7 | `python3 families/check_families.py` | `window theorems verified: 14; open rows checked: 5` |
| Computation 3 | `python3 onestep/check_onestep.py` | `onestep exact for odd m <= 105: moduli=52 max_bound=16543607` |
| Lemma 1; inclusion half of Theorem 2; upper bounds in Theorems 5, 6, 7 and Proposition 7a | `bash lean/checks/run.sh` (Lean 4.24.0, core only) | `lean: lemma1, theorem7, theorem5_upper, edge_mem_E, window_mem, theorem7_upper, row_7_2_upper proved; no sorry; negative controls rejected` |

## 10. AI declaration

The mod 15 theorem and the certificate were produced with OpenAI Codex (see `Rowland-Mod15.pdf`). Codex first computed the mod 105 count; Claude recomputed it, chose and computed the window-coverage table, the mod 3m sharpening and the exactness result, and wrote this draft. Nothing here has yet been independently reviewed.
