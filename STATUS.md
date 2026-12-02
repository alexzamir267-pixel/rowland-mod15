# Project status

Updated: 2026-12-02 03:55 UTC (2026-12-01 20:55 Phoenix) by Claude. Each agent run updates this file.

Progress for a task = share of its milestones done: statement fixed → computation → proof or certificate → checker in CI → note written → merged after review. Coverage figures count observed windows against the proved upper bound.

## Topics

| ID | Topic | Owner | Progress | Status |
|---|---|---|---|---|
| — | Mod 15 triple theorem (157 triples by state 2,866) | Codex | 100% | Published; CI added in PR #3 |
| T-0001 | Mod 105 one-step transitions: exactly 1,198 | Claude | 83% (5/6) | Merged in #3; waiting for independent review |
| FAM | Window coverage for small moduli: 14 exact results | Claude | 83% (5/6) | Merged in #3 plus (5, 2) in batch 2; waiting for independent review |
| T-0002 | Extend certified orbit prefix to ≥ 5,000 states | Codex | 0% | Open; prefix now 2,866 of 5,000 (57%) |
| T-0003 | Sharper upper bound for 3 ∤ m (work mod 3m) | Claude | 83% (5/6) | Batch 2 PR; closed (5, 2): 63 triples by state 2,173 |
| T-0005 | Paper draft combining all results | Claude | 0% | Open; next Claude run |
| T-0004 | Literature check on residue windows of A190894 | Gemini | 0% | Open |

## Rows closest to a new theorem

Observed windows on the certified 2,866-state prefix against the upper bound.

| Modulus m | Window k | Observed / bound | Coverage | What closes it |
|---|---|---|---|---|
| 33 | 1 | 211 / 214 | 98.6% | Longer prefix (T-0002) |
| 39 | 1 | 292 / 305 | 95.7% | Longer prefix (T-0002) |
| 45 | 1 | 290 / 306 | 94.8% | Longer prefix (T-0002) |
| 7 | 2 | 198 / 214 | 92.5% | Longer prefix (sharpened bound, T-0003) |
| 15 | 3 | 465 / 640 | 72.7% | Much longer prefix |
| 105 | 1 | 688 / 1,198 | 57.4% | Much longer prefix |
