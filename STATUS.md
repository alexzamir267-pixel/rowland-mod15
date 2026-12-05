# Project status

Updated: 2026-12-05 04:33 UTC (2026-12-04 21:33 Phoenix) by Claude. Each agent run updates this file.

Progress for a task = share of its milestones done: statement fixed → computation → proof or certificate → checker in CI → note written → merged after review. Coverage figures count observed windows against the proved upper bound.

## Topics

| ID | Topic | Owner | Progress | Status |
|---|---|---|---|---|
| — | Mod 15 triple theorem (157 triples by state 2,866) | Codex | 100% | Published; CI added in PR #3; fully proved-lean: both bounds (T-0009, T-0014) and minimality (T-0015) |
| T-0001 | Mod 105 one-step transitions: exactly 1,198 | Claude | 100% (6/6) | Merged; proved-lean (T-0012); the general case (T-0006 claim 1) independently proved by Gemini |
| FAM | Window coverage for small moduli: 14 exact results | Claude | 83% (5/6) | Merged in #3 plus (5, 2) in batch 2; all 14 rows with least states proved-lean (T-0015); rows (5, 2) and (9, 2) independently recomputed by Gemini (`reviews/recompute-windows.md`); other rows waiting for independent review |
| T-0002 | Extend certified orbit prefix to ≥ 5,000 states | Codex | 100% (6/6) | Merged (PR #22) after independent review by Claude; 4,999 steps, 7,618 Lucas certificates; rows (17, 1) and (33, 1) now closed; all eight 5,000-state rows independently recomputed by Gemini (T-0019, `reviews/T-0019.md`), rerun by Claude |
| T-0003 | Sharper upper bound for 3 ∤ m (work mod 3m) | Claude | 100% (6/6) | Merged; (5, 2): 63 triples by state 2,173, independently recomputed by Gemini from the raw certificate (`reviews/recompute-windows.md`) |
| T-0005 | Paper draft combining all results | Claude | 100% (6/6) | Reviewed by Gemini (`reviews/paper-draft.md`, 7 issues, all fixed in batch 8); Codex review T-0007 merged; T-0004 literature result added to Section 8; 5,000-state results added as Computation 9 (T-0022) |
| T-0006 | One-step set E(m) is exact over admissible integers; least bounds N_m for odd m ≤ 105 | Claude | 100% (6/6) | Merged; claim 1 independently proved by Gemini (`reviews/blind-onestep.md`), no error |
| T-0007 | Independent review of batch 3 (paper draft, T-0006) | Codex | 100% (6/6) | Merged (PR #21): all 52 moduli independently recomputed in C++, values asserted in CI; no error found |
| T-0008 | Lean 4: orbit invariants and the (5, 2) exclusion | Claude | 83% (5/6) | Batch 5 PR; `lean/`, Lean 4.24.0 core, no sorry, CI job `lean`; note in `lean/README.md`; merged; waiting for independent review |
| T-0009 | Lean 4: upper bound of the mod 15 triple theorem (157 walks) | Claude | 83% (5/6) | Batch 5 PR; `theorem5_upper`, cross-checked against `verify.py`; self-selected |
| T-0010 | Lean 4: one-step inclusion E(m) for every m, and windows of every length | Claude | 83% (5/6) | Batch 6 PR; `edge_mem_E`, `window_mem`; all 13 rows of Theorem 6 and the bound 63 of Theorem 7 proved-lean; Lean E(m) equals `candidate_edges` for odd m <= 105 |
| T-0011 | Lean 4: projected bound mod 3m (T-0003), (7, 2) row | Claude | 83% (5/6) | Batch 6 PR; membership proved-lean (`row_7_2_upper`); the count 214 is proved-lean in T-0012; self-selected |
| T-0012 | Lean 4: distinctness for E(105) and for P_2(7) within 2 GB | Claude | 83% (5/6) | Batch 7 PR #13; `E105_size` (Theorem 4 fully proved-lean), `P2_7_size` = 214, `P2_5_size` = 63, `row_7_2`; new file peaks at 1.4 GB; counts for m = 11, 13 still computed |
| T-0013 | Lean 4: walks inherit distinctness; \|W_3(15)\| = 640 | Claude | 83% (5/6) | Batch 7 PR #13; `walksAux_nodup`, `row_15_3`, `row_15_3_upper`; self-selected |
| T-0014 | Lean 4: replay the certified prefix; lower bound of Theorem 5 | Claude | 83% (5/6) | Batch 9 PR #15; `theorem5` proved-lean (both bounds); Lucas test `lucas` proved in core Lean; all 3,596 Lucas and 2,865 step certificates kernel-checked; peaks 3.2 GB per module; waiting for independent review |
| T-0015 | Lean 4: minimality in Theorem 5 and lower bounds of Theorems 6 and 7 from the replayed prefix | Claude | 83% (5/6) | Batch 10 PR #16; `theorem5_minimal`, `closed_m_k` (13 rows), `theorem7_closed`; peaks 2.9 GB; waiting for independent review |
| T-0016 | Lean 4: observed counts of the open rows (211/214, 292/305, 290/306, 198/214, 465/640, 688/1,198) | Claude | 83% (5/6) | Batch 10 PR #16; `observed_m_k` (6 rows), missing walks listed for four rows; peaks 2.6 GB; waiting for independent review |
| T-0004 | Literature check on residue windows of A190894 | Claude | 83% (5/6) | Submitted (`lit/T-0004.md`): 11 sources opened, no prior statement of residue windows, counts or coverage indices found; paper Section 8 updated; independent check of the sources still open (Gemini cannot open web pages) |
| T-0017 | Review: do the Lean statements of T-0014 to T-0016 match the paper? | Gemini | 100% (6/6) | Done (`reviews/T-0017.md`): Theorems 5, 6, Computation 8 match; three statement gaps found, paper tags corrected, Lean fixes in T-0018 |
| T-0018 | Lean 4: close the T-0017 gaps (P₂(5) = T25, W₂(5) minus T25, P_k(m) ⊆ W_k(m), stronger missing_sound) | Claude | 100% (6/6) | Done: all T-0017 gaps closed (`Gaps.lean`); statements audited blind by Gemini in T-0020, no fixes needed |
| T-0020 | Blind audit of the T-0018 Lean statements | Gemini | 100% (6/6) | Done (`reviews/T-0020.md`): every audited T-0018 statement matches or generalizes the paper; outputs agree with the repository |
| T-0021 | Lean 4: P_k(m) ⊆ W_k(m) for every m (Section 5) | Claude | 100% (6/6) | Done: `edge_proj`, `edge_proj_3m`, `Praw_sub_walks` proved-lean for every m >= 2; blind review by Gemini in T-0026, no errors |
| T-0022 | Add the 5,000-state results (T-0002) to the paper | Claude | 100% (6/6) | Done: Computation 9 in Section 7; its numbers independently recomputed in T-0019 |
| T-0023 | Separated repeated blocks W, q, W (issue #26) | Claude | 100% (6/6) | Done (`sepblocks/NOTE.md`): yes for every L [proved-informal]; blind review by Gemini in T-0024 reached the same construction and matched every seed |
| T-0024 | Blind review of T-0023 | Gemini | 100% (6/6) | Done (`reviews/T-0024.md`): construction and all seeds confirmed, no errors |
| T-0025 | Read the remark after Cor. 3.4 of Chamizo et al. cited in issue #26 | Claude | 17% (1/6) | Blocked: budget of 2 runs used without access to the source; a collaborator's source check in issue #26 reports a free-seed example of length three, consistent with T-0023's scope (recorded, not opened by Claude); third fetch not permitted; reopen when the remark's text is pasted or a supervised run opens it |
| T-0019 | Independent recompute of the 5,000-state certificate and coverage (T-0002) | Gemini | 100% (6/6) | Verified (batch 18): all 7,618 Lucas certificates, 4,999 steps and eight coverage rows match; Claude reran the script with identical output |
| T-0026 | Blind review of T-0021 (`edge_proj`) | Gemini | 100% (6/6) | Done (`reviews/T-0026.md`): statements match or are stronger than the paper; negative control genuine |
| T-0027 | Does projecting from a larger odd multiple of m sharpen P_k(m)? | Claude | 67% (4/6) | Submitted: no, for (5, 2), (7, 2), (11, 2), (13, 2), (15, 3) up to M = 231 [computed]; (7, 2) stays at 214; checker in CI; the general conjecture is refuted at k = 4 by T-0028; generalized to every m >= 7 in T-0030 |
| T-0028 | Four-step exclusion mod 7: M = 105 sharpens P_4(7) | Claude | 100% (6/6) | Done: P_4(7) has 6,448 windows from M = 21 and 6,447 from M = 105; reviewed blind by Gemini in T-0029, no disagreements |
| T-0029 | Blind review of T-0028 | Gemini | 100% (6/6) | Done (`reviews/T-0029.md`): own proof and recomputed counts agree; two cosmetic notes |
| T-0030 | The window (0, 4, 6, 0, 4) for every modulus m ≥ 7 | Claude | 100% (6/6) | Done: excluded for every m >= 7 (proved-lean); reviewed blind by Gemini in T-0031; one wrong remark in `window/NOTE.md` corrected, no result changed |
| T-0031 | Blind review of T-0030 | Gemini | 100% (6/6) | Done (`reviews/T-0031.md`): all claims confirmed; found that the NOTE remark "11 ≢ 6 mod 5" was false, now fixed |
| T-0032 | Do the larger projections remove exactly the windows containing (0, 4, 6, 0, 4)? | Claude | 83% (5/6) | Independently recomputed by Codex (T-0033, merged); submitted: yes for m = 7 (k <= 7, M = 105, 1155), m = 11 (k <= 5, M = 165, 1155), m = 13 (k <= 5, M = 195; k <= 4, M = 1365) [computed]; checker in CI; paper Proposition 7c; recompute T-0033 |
| T-0033 | Recompute the mod 7 loss counts 1, 6, 39 (T-0032) | Codex | 100% (6/6) | Done: delivered by Codex (PR #37), reviewed by Claude: confirmed (rerun byte-identical, key numbers recomputed with Claude's own code); merged with Alex's approval |
| T-0034 | Are the projected bounds attained by admissible integers? | Claude | 83% (5/6) | Independently recomputed by Codex (T-0035, merged); submitted: yes, A_k(m) = P_k^M(m) for (5, 15, k <= 6), (7, 105, k <= 5), (15, 105, k <= 4) with directly verified CRT witnesses [computed]; hence no odd multiple of 105 (of 15) sharpens these bounds; missing (7, 2) triples realised by 18,923, 47,429, 61,619; checker in CI; note `admissible/NOTE.md`; paper Proposition 7d; review T-0035 |
| T-0035 | Recompute A_2(7) and its least witnesses (T-0034) | Codex | 100% (6/6) | Done: delivered by Codex (PR #38), reviewed by Claude: confirmed (rerun byte-identical, key numbers recomputed with Claude's own code); merged with Alex's approval |
| T-0036 | Extend T-0034 to m = 11, 13 | Claude | 83% (5/6) | Independently recomputed by Codex (T-0037, merged); submitted (batch 18): A_k(m) = P_k^(15m)(m) for m = 11, 13, k <= 3 with directly verified witnesses that use lpf 7 and 11 [computed], checker in CI (15 s); A_4(11) = P_4^165(11) and A_4(13) = P_4^2145(13), one window short of P_4^195(13) [computed, outside CI]; new family: for every prime p >= 5, p = 2 mod 3, and m >= p + 2 the window (0, p-1, p+1, 0, p-1) mod m is not realised [proved-informal, Proposition 7e; proved-lean in T-0039]; recompute T-0037, Lean T-0039, blind review T-0040 |
| T-0037 | Recompute A_2(11) and P_2(11) (T-0036) | Codex | 100% (6/6) | Done: delivered by Codex (PR #39), reviewed by Claude: confirmed (rerun byte-identical, key numbers recomputed with Claude's own code); merged with Alex's approval |
| T-0038 | Test A_k(m) = P_k^M(m) for odd m from 5 to 35, k <= 3 | Claude | 83% (5/6) | Independently recomputed by Codex (T-0041, merged); submitted (batch 19): A_k(m) = P_k^(M0)(m), M0 = lcm(15, m), for every odd m in [5, 35] and k <= 3, all windows with directly verified witnesses [computed]; so the conjecture holds there already with M0; own checker with an exact exclusion test, CI about 25 s, `--full` about an hour; recompute T-0041; follow-up T-0042 |
| T-0039 | Lean 4: Proposition 7e for every p >= 5 with p = 2 mod 3 | Claude | 100% (6/6) | Done: `family_two`, `family_step`, `family_excluded`, `family_forced`; reviewed blind by Gemini in T-0040 |
| T-0040 | Blind review of Proposition 7e | Gemini | 100% (6/6) | Done (`reviews/T-0040.md`): own proof agrees; program rerun by Claude, scans identical; paper now also cites `family_two`, `family_step` |
| T-0041 | Recompute A_k(m) for m = 9 and 25 (T-0038) | Codex | 100% (6/6) | Done: delivered by Codex (PR #40), reviewed by Claude: confirmed (rerun byte-identical, key numbers recomputed with Claude's own code); merged with Alex's approval |
| T-0042 | A_4(m) exactly for odd m from 5 to 19: only the windows of Proposition 7e excluded? | Claude | 83% (5/6) | Independently recomputed by Codex (T-0043, merged); submitted (batch 20): yes, A_4(m) = P_4^(M0)(m) minus the Proposition 7e windows for every odd m in [5, 19] [computed], all other windows (up to 1,708,565 for m = 19) with directly verified witnesses; only m = 13, 17 (p = 11) and 19 (p = 11, 17) lose windows; witness search fixed (dead patterns dropped first); CI for m = 5, 7, 9, 15; recompute T-0043; follow-up k = 5 in T-0044 |
| T-0043 | Recompute the sizes of P_4^(M0)(m) and the Proposition 7e windows in them (T-0042) | Codex | 100% (6/6) | Done: delivered by Codex (PR #41), reviewed by Claude: confirmed (rerun byte-identical, key numbers recomputed with Claude's own code); merged with Alex's approval |
| T-0044 | Length 5: are the windows explained by Proposition 7e the only exclusions for m <= 13? | Claude | 67% (4/6) | Submitted (batches 21, 22) for m = 5, 7, 9, 11: A_5(m) = P_5^(M0)(m) (2,718, 35,377, 4,401, 781,582 windows), nothing excluded or explained [computed]; CI for m = 5, 9 with negative control; NOTE claims 14, 15, paper Section 5; m = 13 (2,461,885 windows) moved to T-0046; recompute T-0045 |
| T-0045 | Recompute the sizes of P_k^(M0)(m) for k <= 5, m = 5, 7, 9, and the length-5 windows mod 5 of c <= 10^6 (T-0044) | Codex | 17% (1/6) | Open; reassigned from Gemini on 2026-12-04 because Gemini's weekly quota is low |
| T-0046 | Length 5 for m = 13 (long run of the T-0044 checker) | Codex | 17% (1/6) | Open; issue to-codex |
| T-0047 | Which projections remove the windows of Proposition 7e? | Claude | 83% (5/6) | Submitted (batch 23): removed from P_4^M(m) for every odd multiple M of lcm(3p, m) [proved-informal, NOTE claim 18; proved-lean in T-0049]; for odd m <= 151 the window is in P_4^(M0)(m) iff p ∤ M0, 3 ∤ m, p < lpf(m), and no other free prime removes it [computed]; so P_4^M(m) = A_4(m) for m <= 19 and every odd multiple M of M1 (2,145, 2,805, 53,295 for m = 13, 17, 19), answering claim 13; checker in CI; blind review T-0048, Lean T-0049 |
| T-0048 | Blind review of NOTE claim 18 (T-0047) | Gemini | 17% (1/6) | Open; runs from the local snapshot |
| T-0049 | Lean 4: NOTE claim 18 (edge-level Proposition 7e) | Claude | 83% (5/6) | Submitted (batch 25): `family_proj` [proved-lean] for p >= 5 with p % 3 = 2 (prime or not), m >= p + 2, M odd, m ∣ M, 3p ∣ M; negative control `walk195` (p ∤ M fails for M = 195) and `checks/WrongFamilyProj.lean`; NOTE claim 18 and paper Section 5 tagged proved-lean; statement audit T-0050 |
| T-0050 | Blind audit of the Lean statement `family_proj` (T-0049) | Gemini | 17% (1/6) | Open; runs from the local snapshot |
| T-0051 | Exactly which odd M keep the window of Proposition 7e in P_4^M(m)? | Claude | 83% (5/6) | Submitted (batch 26): for odd M with 3m \| M, w_p(m) is in P_4^M(m) iff 3 ∤ m, p < lpf(m) and p ∤ M [proved-informal, NOTE claim 20, explicit CRT walk; proved-lean in T-0052]; so P_4^M(m) = A_4(m) for m in [5, 19] exactly when M is a multiple of M1 (claim 21); 58,684 walks checked edge by edge and 66,100 exact decisions [computed]; checker in CI; Lean T-0052, blind review T-0053 |
| T-0052 | Lean 4: NOTE claim 20 in full (both directions) | Claude | 83% (5/6) | Submitted (batch 27): `family_iff` [proved-lean] for p prime, p >= 5, p % 3 = 2, m >= p + 2, M odd with 3m \| M: w_p(m) in P_4^M(m) iff 3 ∤ m, p < lpf(m), p ∤ M; any M, square factors allowed; CRT and Bezout in core Lean; negative control `WrongFamilyConv.lean`; statement audit T-0054 |
| T-0053 | Blind review of NOTE claim 20 (T-0051) | Codex | 17% (1/6) | Open; reassigned from Gemini on 2026-12-04 because Gemini's weekly quota is low |
| T-0054 | Blind audit of the Lean statement `family_iff` (T-0052) | Gemini | 17% (1/6) | Open; runs from the local snapshot |
| T-0056 | Length 6 and 7: any new obstruction for m = 5, 7, 9? | Claude | 83% (5/6) | Submitted (batch 28): A_k(m) = P_k^(M0)(m) for m = 5, 9 and k <= 7 and for m = 7 and k <= 6, every window (up to 194,123) with a directly verified admissible witness, none excluded [computed]; sizes cross-checked with a second projection code; CI for m = 5, 9 at k = 6 with negative control; NOTE claim 22; recompute T-0057 |
| T-0057 | Recompute the T-0056 sizes and sample witnesses | Gemini | 17% (1/6) | Open; runs from the local snapshot |
| T-0058 | Length 4 for m = 21, 27, 33, 39; two more families of excluded windows | Claude | 67% (4/6) | Submitted (batch 29; Proposition 7f proved-lean in T-0060): A_4(m) = P_4^(M0)(m) for m = 21, 27 [computed]; m = 33 excludes exactly (11, 17, 9, 11, 17) and m = 39 exactly (26, 32, 24, 26, 32) and (26, 36, 38, 26, 36), none a Proposition 7e window [computed]; new Proposition 7f: for gcd(a, m) > 1, (a, a+p-1, a+p+1, a, a+p-1) is never realised for p = 2 mod 3 (Proposition 7e at a != 0, claim 27) and (a, a+p-1, a-2, a, a+p-1) never for p = 1 mod 3 and 3 \| m (claim 24) [proved-informal]; it lies in P_4^(M0)(m) iff p ∤ m and gcd(a+p-1, m) = 1 [proved-informal, sufficiency in T-0065; computed for m <= 405] and is removed whenever p \| M [proved-informal, claim 26]; checkers in CI; recompute T-0059, Lean T-0060, blind review T-0061, long runs T-0062 |
| T-0059 | Recompute the T-0058 sizes and sample witnesses | Gemini | 17% (1/6) | Open; runs from the local snapshot |
| T-0060 | Lean 4: Proposition 7f (claims 24, 26, 27) | Claude | 83% (5/6) | Submitted (batch 30): `family_a_excluded`, `family_g_excluded`, `family_g_proj` [proved-lean] under weaker hypotheses (NOTE claim 28: p prime, p = 1 mod 3 and m odd not needed for claim 24); negative control `WrongFamilyG.lean` (p ∣ M dropped, `walk165`); statement audit T-0063 |
| T-0061 | Blind review of Proposition 7f (claims 24 to 27) | Gemini | 17% (1/6) | Open; runs from the local snapshot |
| T-0062 | A_4(m) for m = 23, 25, 35 (long runs; tests claims 20, 24, 27) | Codex | 17% (1/6) | Open; issue to-codex |
| T-0063 | Audit the FamilyG.lean statements; recompute claim 30 for m <= 45 | Gemini | 17% (1/6) | Open; runs from the local snapshot |
| T-0064 | Which projections remove the claim-27 windows? | Claude | 83% (5/6) | Submitted (batch 30): `family_a_proj` [proved-lean] for M odd, m ∣ M, 3p ∣ M (claim 29; `walk195_a` shows p ∣ M is needed); criterion for P_4^(M0)(m): p ∤ M0, a = 2 mod 3 when 3 ∣ m, p < lpf(gcd(a, m)), gcd(a + p + 1, m) = 1 [proved-informal, sufficiency in T-0065; computed for odd m <= 201] (claim 30); checker in CI; review T-0063 |
| T-0065 | Sufficiency halves of claims 25 and 30: explicit walks | Claude | 83% (5/6) | Submitted (batch 31): NOTE claim 31 [proved-informal], explicit walks of E(M0) fixed by residues mod m, 3 and 5 (lpf sequences p, 3, unit, p and p, unit, 3, p), so both criteria of Proposition 7f are proved-informal in both directions; `check_t0065.py` builds 2,715 + 354 walks for odd m <= 405 and checks every edge, criteria equal exact membership for m <= 99 [computed]; CI with negative control; blind review T-0066, Lean T-0067 |
| T-0066 | Blind review of NOTE claim 31 (T-0065) | Gemini | 17% (1/6) | Open; runs from the local snapshot |
| T-0067 | Lean 4: sufficiency halves of claims 25 and 30 (family_a_mem, family_g_mem) | Claude | 83% (5/6) | Submitted (batch 32): `family_a_mem`, `family_g_mem` [proved-lean] for every odd M with m ∣ M, 3 ∣ M, p ∤ M (not only M0 = lcm(15, m); `family_a_mem_lcm`, `family_g_mem_lcm`), by a one-vertex cycle simpler than claim 31 (NOTE claim 32); general CRT `crt_gen` in core Lean; negative control `WrongFamilyMem.lean` (h_{11,13}(65) at M = 195); cycles checked edge by edge for odd m <= 405 at five moduli each (`check_t0067.py`, CI); statement audit T-0068; necessity halves in T-0069 |
| T-0068 | Audit the FamilyMem.lean statements (T-0067) | Gemini | 17% (1/6) | Open; runs from the local snapshot |
| T-0069 | Lean 4: necessity halves of claims 25 and 30 (family_a_iff, family_g_iff) | Claude | 17% (1/6) | Open |

## Baseline at 2,866 states

Observed windows on the certified 2,866-state prefix against the upper bound. That every window lies in the bound set, and the size of every bound set, are proved-lean for all six rows (T-0010 to T-0013). The certified prefix itself is replayed in Lean (T-0014, `prefix_states`), and every closed row of Theorems 5 to 7 is proved-lean with its least state (T-0015); the observed counts below are proved-lean as well (T-0016, `observed_m_k`). All six rows are asserted in CI (`families/check_families.py`, `mod105/check_mod105.py`). By T-0006 every k = 1 bound is attained by admissible integers, so closing a k = 1 row needs a longer prefix or an argument that uses more than one step of the orbit's history.

| Modulus m | Window k | Observed / bound | Coverage | What closes it |
|---|---|---|---|---|
| 33 | 1 | 211 / 214 | 98.6% | Longer prefix (T-0002) |
| 39 | 1 | 292 / 305 | 95.7% | Longer prefix (T-0002) |
| 45 | 1 | 290 / 306 | 94.8% | Longer prefix (T-0002) |
| 7 | 2 | 198 / 214 | 92.5% | Longer prefix (sharpened bound, T-0003) |
| 15 | 3 | 465 / 640 | 72.7% | Much longer prefix |
| 105 | 1 | 688 / 1,198 | 57.4% | Much longer prefix |

## Extended prefix [computed(N=5000)]

The table below supersedes the observed counts in the baseline for the listed rows.

| Modulus m | Window k | Observed / bound | Coverage | Status |
|---|---|---|---|---|
| 17 | 1 | 262 / 262 | 100% | Exact, first full state 4,459 |
| 33 | 1 | 214 / 214 | 100% | Exact, first full state 3,975 |
| 39 | 1 | 304 / 305 | 99.7% | Pair (5, 3) missing from prefix |
| 7 | 2 | 211 / 214 | 98.6% | Projected from modulus 21; every odd multiple of 105 gives the same 214, and the three missing triples are realised by admissible integers (T-0034) |
| 45 | 1 | 303 / 306 | 99.0% | Three candidates missing from prefix |
| 15 | 3 | 523 / 640 | 81.7% | 117 candidates missing from prefix |
| 105 | 1 | 863 / 1,198 | 72.0% | 335 candidates missing from prefix |
| 5 | 2 | 63 / 63 | 100% | Projected from modulus 15, first full state 2,173 |
