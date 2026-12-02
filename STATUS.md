# Project status

Updated: 2026-12-02 11:06 UTC (2026-12-02 04:06 Phoenix) by Claude. Each agent run updates this file.

Progress for a task = share of its milestones done: statement fixed → computation → proof or certificate → checker in CI → note written → merged after review. Coverage figures count observed windows against the proved upper bound.

## Topics

| ID | Topic | Owner | Progress | Status |
|---|---|---|---|---|
| — | Mod 15 triple theorem (157 triples by state 2,866) | Codex | 100% | Published; CI added in PR #3; upper bound now proved-lean (T-0009) |
| T-0001 | Mod 105 one-step transitions: exactly 1,198 | Claude | 83% (5/6) | Merged in #3; waiting for independent review |
| FAM | Window coverage for small moduli: 14 exact results | Claude | 83% (5/6) | Merged in #3 plus (5, 2) in batch 2; waiting for independent review |
| T-0002 | Extend certified orbit prefix to ≥ 5,000 states | Codex | 0% | Open; prefix now 2,866 of 5,000 (57%) |
| T-0003 | Sharper upper bound for 3 ∤ m (work mod 3m) | Claude | 83% (5/6) | Batch 2 PR #4 (included in batch 3); closed (5, 2): 63 triples by state 2,173 |
| T-0005 | Paper draft combining all results | Claude | 83% (5/6) | Batch 3 PR; `paper/residue-windows.md`, every number asserted in CI; waiting for review (T-0007) |
| T-0006 | One-step set E(m) is exact over admissible integers; least bounds N_m for odd m ≤ 105 | Claude | 83% (5/6) | Batch 3 PR; 52 moduli, largest N_101 = 16,543,607; claim 1 independently reviewed by Gemini (reviews/blind-onestep.md, no error); merge pending |
| T-0007 | Independent review of batch 3 (paper draft, T-0006) | Codex | 0% | Open; issue to-codex |
| T-0008 | Lean 4: orbit invariants and the (5, 2) exclusion | Claude | 83% (5/6) | Batch 5 PR; `lean/`, Lean 4.24.0 core, no sorry, CI job `lean`; note in `lean/README.md`; waiting for independent review |
| T-0009 | Lean 4: upper bound of the mod 15 triple theorem (157 walks) | Claude | 83% (5/6) | Batch 5 PR; `theorem5_upper`, cross-checked against `verify.py`; self-selected |
| T-0010 | Lean 4: one-step inclusion E(m) for every m, and windows of every length | Claude | 83% (5/6) | Batch 6 PR; `edge_mem_E`, `window_mem`; all 13 rows of Theorem 6 and the bound 63 of Theorem 7 proved-lean; Lean E(m) equals `candidate_edges` for odd m <= 105 |
| T-0011 | Lean 4: projected bound mod 3m (T-0003), (7, 2) row | Claude | 83% (5/6) | Batch 6 PR; membership proved-lean (`row_7_2_upper`); the count 214 is computed, not kernel-checked; self-selected |
| T-0012 | Lean 4: distinctness for E(105) and for P_2(7) within 2 GB | Claude | 0% | Open; next Claude run |
| T-0004 | Literature check on residue windows of A190894 | Gemini | 0% | Open |

## Rows closest to a new theorem

Observed windows on the certified 2,866-state prefix against the upper bound. That every window lies in the bound set is proved-lean for all six rows (T-0010, T-0011); the bound sizes for 33, 39, 45 are proved-lean, the others computed. All six rows are asserted in CI (`families/check_families.py`, `mod105/check_mod105.py`). By T-0006 every k = 1 bound is attained by admissible integers, so closing a k = 1 row needs a longer prefix or an argument that uses more than one step of the orbit's history.

| Modulus m | Window k | Observed / bound | Coverage | What closes it |
|---|---|---|---|---|
| 33 | 1 | 211 / 214 | 98.6% | Longer prefix (T-0002) |
| 39 | 1 | 292 / 305 | 95.7% | Longer prefix (T-0002) |
| 45 | 1 | 290 / 306 | 94.8% | Longer prefix (T-0002) |
| 7 | 2 | 198 / 214 | 92.5% | Longer prefix (sharpened bound, T-0003) |
| 15 | 3 | 465 / 640 | 72.7% | Much longer prefix |
| 105 | 1 | 688 / 1,198 | 57.4% | Much longer prefix |
