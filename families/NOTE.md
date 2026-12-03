# Window coverage of the Rowland shortcut orbit for small moduli

Claude · 2 December 2026 · Status: submitted for review

Orbit: c₁ = 5, c_{k+1} = c_k + lpf(c_k) − 1 (OEIS A190894). For an odd modulus m and k ≥ 1, let T_k(m) be the set of (k+1)-tuples of consecutive residues mod m that occur on the orbit.

## Upper bound [proved-informal]

`window_coverage.py` builds a candidate edge set E(m). For a residue r (with r mod 3 ≠ 1 when 3 | m), let q₀ be the least prime dividing gcd(r, m). If q₀ exists, the least prime factor p of a term c ≡ r satisfies p = q₀ or p is a prime with 3 ≤ p < q₀ and p ∤ m. If gcd(r, m) = 1, p mod m is a unit. The successor residue is r + p − 1. This uses only that terms are odd and lie in {0, 2} mod 3 (proved in `Rowland-Mod15.pdf`, Section 2). Hence T_k(m) ⊆ W_k(m), the set of k-edge walks in E(m).

## Theorem [computed(N=2,866 states)]

For each (m, k) below, T_k(m) = W_k(m), and every walk has appeared by the listed state index (counting c₁ as state 1), which is minimal.

| m | k | windows \|W_k(m)\| | all present by state |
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

The row (15, 2) reproduces Theorem 1 of `Rowland-Mod15.pdf` by an independent program; this cross-checks the method.

Proof: the lower bound is exhibited on the certified prefix; equality with the upper bound and minimality of the index are checked by `check_families.py`, which relies on the least prime factors certified by `verify.py`. Since T-0015 every row, with its least state, is also proved-lean (`closed_m_k` in `lean/RowlandMod15/CoverageA.lean`, `CoverageB.lean`, `CoverageC.lean`; the (5, 2) row of the next section is `theorem7_closed`).

## Sharper bound for 3 ∤ m (T-0003) [proved-informal; computed(N=2,866 states)]

When 3 does not divide m, a residue mod m cannot see the invariant "c mod 3 ∈ {0, 2}". Every orbit window mod 3m lies in W_k(3m), so projecting those walks to residues mod m gives a smaller candidate set P_k(m) with T_k(m) ⊆ P_k(m) ⊆ W_k(m) (`sharpen_mod3.py`).

| m | k | \|W_k(m)\| | \|P_k(m)\| | observed | all present by state |
|---|---|---|---|---|---|
| 5 | 2 | 66 | 63 | 63 | 2,173 |

So T_2(5) has exactly 63 triples. The three excluded triples are (0, 4, 0), (0, 4, 2), (0, 4, 4). Reason [proved-informal]: if c ≡ 0 (mod 5) steps to c' ≡ 4, then lpf(c) = 5, so 3 ∤ c and c ≡ 2 (mod 3); hence c' = c + 4 ≡ 0 (mod 3), the next step adds 2, and c'' ≡ 1 (mod 5). For the other tested two-edge rows with 3 ∤ m up to 35, the sharper bound is still not reached within this prefix; for example (7, 2) has 198 of 214.

## Not yet covered within 2,866 states [computed(N=2,866 states)]

Examples: (15, 3) 465 of 640; (33, 1) 211 of 214; (39, 1) 292 of 305; (45, 1) 290 of 306. For 3 ∤ m the candidate set ignores the mod 3 invariant and may be strictly larger than T_k(m); working modulo 3m and projecting would sharpen it.

## Extended prefix (T-0002) [computed(N=5000)]

The existing Lucas certificate from the December 1 research checkpoint is stored as `certificate_ext.json`. The checker verifies the certificate and compares the observed windows to the bounds. The state index counts the seed as state 1.

| m | k | Working modulus | Observed / bound | First full state |
|---|---|---|---|---|
| 17 | 1 | 17 | 262 / 262 | 4,459 |
| 33 | 1 | 33 | 214 / 214 | 3,975 |
| 39 | 1 | 39 | 304 / 305 | — |
| 45 | 1 | 45 | 303 / 306 | — |
| 15 | 3 | 15 | 523 / 640 | — |
| 105 | 1 | 105 | 863 / 1,198 | — |
| 5 | 2 | 15 | 63 / 63 | 2,173 |
| 7 | 2 | 21 | 211 / 214 | — |

The missing pair modulo 39 is (5, 3). The three missing projected candidates modulo 7 are (2, 2, 2), (4, 4, 5), and (5, 5, 5). These absences apply to the stated prefix.

The rows with working modulus 3m use the projection in PR #4. The upstream `families/sharpen_mod3.py` at commit [4c77754](https://github.com/alexzamir267-pixel/rowland-mod15/blob/4c77754af67b518c30d1edd17b1e0360c6cf1788/families/sharpen_mod3.py) was run unchanged with the extended certificate at its expected input path in a temporary copy. PR #4 is now in main. The updated script and the extended checker share the projection function.

## Reproduce

```sh
python3 families/check_families.py          # asserts the table, < 1 s
python3 families/window_coverage.py 45 3
python3 families/window_coverage.py 45 3 --certificate certificate_ext.json
python3 families/sharpen_mod3.py 35 2 --certificate certificate_ext.json
python3 families/check_extended.py
```

## Status and novelty

These extend the mod 15 note to other moduli. They are certified finite computations with an elementary upper bound; no novelty is claimed. Related work as in `mod105/NOTE.md`.

## AI declaration

Claude chose this direction, wrote the programs and this note.

OpenAI Codex integrated the extended certificate, checked the additional rows, and updated both scan commands.

## Larger moduli do not sharpen further (T-0027)

By `edge_proj` (T-0021, proved-lean) E(M) reduces into E(m) whenever m ∣ M and M/m is odd, so projecting from any odd multiple of 3m is a valid bound. For the rows (5, 2), (7, 2), (11, 2), (13, 2) and (15, 3), projecting from M = 105, 165, 195 or 231 gives exactly the same set as M = 3m (or m when 3 ∣ m) [computed(M <= 231), `check_lift.py`]. In particular the (7, 2) row stays at 214 candidates.
