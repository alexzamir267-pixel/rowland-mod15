# Lean 4 proofs (T-0008 to T-0021)

Toolchain: `leanprover/lean4:v4.24.0` (pinned in `lean-toolchain`). No Mathlib: the
project uses Lean core only, so it builds in seconds and needs no cache. The least
prime factor is defined here as `lpf` (bounded search for the least divisor d >= 2);
`lpf_spec` proves that for n >= 2 it divides n, is at least 2, and is at most every
divisor d >= 2. These three properties characterise Mathlib's `Nat.minFac` on n >= 2,
so the statements agree with the task text [proved-informal; not checked against Mathlib].

| Lean name | Statement | Paper |
|---|---|---|
| `lemma1` | for k >= 1, c k is odd and c k % 3 is 0 or 2 | Lemma 1 |
| `theorem7` | c k % 5 = 0 and c (k+1) % 5 = 4 imply c (k+2) % 5 = 1 | exclusion in Theorem 7 |
| `exclusion_step` | the same for every admissible integer, not only orbit terms | Section 5 |
| `edge_mem` | for admissible n, (n % 15, step n % 15) is in E15 (38 edges) | Theorem 2 for m = 15, inclusion only |
| `theorem5_upper` | for k >= 1, (c k % 15, c (k+1) % 15, c (k+2) % 15) is in W2 | upper bound of Theorem 5 |
| `W2_length`, `W2_nodup` | W2 has exactly 157 distinct elements | Theorem 5 |
| `edge_mem_E` | for every m >= 1 and admissible n, (n % m, step n % m) is in E m | Theorem 2, inclusion, every m |
| `window_mem` | for m >= 1, k and j >= 1, the residues of c j, ..., c (j+k+1) mod m form a walk in `walksAux (E m) k` | T_k(m) ⊆ W_k(m) |
| `row_m_k` (13 theorems) | the walk set of each row of Theorem 6 has the listed size and no repeats | Theorem 6 upper bounds |
| `E33_size`, `E39_size`, `E45_size`, `E105_length` | \|E(m)\| = 214, 305, 306 (length and no repeats); E(105) has length 1,198 | open k = 1 rows of STATUS.md; Theorem 4 |
| `T25_size`, `theorem7_upper` | every mod 5 window of three states lies in T25, 63 of the 66 walks | upper bound of Theorem 7 |
| `win_proj`, `window_mem_Praw` | a window mod m is the reduction of a walk in E(3m) (`Sharpen.lean`) | Section 5, every m |
| `row_5_2_upper`, `row_7_2_upper` | every window of three states mod 5 (mod 7) lies in `Praw 5 1` (`Praw 7 1`) | (5, 2) and (7, 2) rows |
| `E_nodup`, `E105_size` | E(m) has no repeats if each successor list has none; \|E(105)\| = 1,198, length and no repeats (`Distinct.lean`) | Theorem 4 |
| `dedupBy_spec`, `P2_5_size`, `P2_7_size`, `row_7_2` | `P2 m` is duplicate-free with the members of `Praw m 1`; it has 63 (m = 5) and 214 (m = 7) elements; every mod 7 window of three states lies in `P2 7` | Proposition 7a, (7, 2) row |
| `lucas` | Lucas's primality test: a^(n-1) = 1 (mod n), n - 1 = product of the listed prime powers, and a^((n-1)/q) /= 1 (mod n) for each listed q imply n prime (`Lucas.lean`) | used by T-0014 |
| `lpf_of_fac` | if c is a product of prime powers, lpf c is the least listed prime | used by T-0014 |
| `tree_ok`, `steps_ok`, `prefix_states` | the kernel accepts all 3,596 Lucas certificates and 2,865 step certificates of `certificate.json`, so entry i of the replayed list is c (i + 1) for i <= 2865 (`Prefix*.lean`) | certified prefix |
| `theorem5_lower`, `theorem5` | every triple of W2 occurs as a mod 15 window c k, c (k+1), c (k+2) with 1 <= k <= 2864; hence the set of windows is exactly W2 | Theorem 5, both bounds |
| `walksAux_nodup`, `row_15_3`, `row_15_3_upper` | walks over a duplicate-free edge list have no repeats, for every length; \|W_3(15)\| = 640; every mod 15 window of four states is in W_3(15) (`Walks.lean`) | (15, 3) row |
| `cover_sound`, `row_closed` | a passing `coverOK` check gives witnesses for every walk and a last window that is new; with an upper bound this closes the row at that state (`Windows.lean`) | used by T-0015 |
| `resL_check`, `resL_mod` | the literal residue list equals the replayed states mod 135135, so entry i of `resL.map (· % m)` is c (i + 1) mod m for m dividing 135135 (`CoverBridge.lean`) | certified prefix |
| `closed_m_k` (13 theorems), `theorem7_closed` | the mod m windows of k + 1 states are exactly W_k(m) (T25 for Theorem 7), all occur by the listed state N, and not all by state N - 1 (`Coverage*.lean`) | Theorems 6 and 7 in full |
| `theorem5_minimal` | (c 2864, c 2865, c 2866) mod 15 = (14, 2, 5), and no window c k, c (k+1), c (k+2) with k <= 2863 is (14, 2, 5) | minimality in Theorem 5 |
| `observed_iff`, `encR_inj`, `maskOf_testBit` | with a bit mask of the windows of a list, a walk of the bound is observed exactly when its bit is set (`Observed.lean`) | used by T-0016 |
| `observed_m_k` (6 theorems) | within the first 2,866 states the windows of the open rows are exactly the literal lists `obsL_m_k`, of sizes 211 (33, 1), 292 (39, 1), 290 (45, 1), 198 (7, 2), 465 (15, 3) and 688 (105, 1), without repeats; for the first four rows the missing walks are listed (`ObsA.lean`, `ObsB.lean`, `ObsC.lean`) | open rows of Section 7; Computation 8 |
| `P2_5_eq_T25`, `W2_5_diff_T25`, `not_mem_W2_5_043` | P_2(5) and T25 have the same members; W_2(5) has no repeated walk and W_2(5) minus T25 is exactly (0, 4, 0), (0, 4, 2), (0, 4, 4); (0, 4, 3) is not in W_2(5) (`Gaps.lean`) | Theorem 7, T-0017 gaps 1 and 2 |
| `walks_proj`, `Praw_sub_walks_5`, `Praw_sub_walks_7` | if every edge of E(M) reduces mod m to an edge of E(m), every walk does, for every length; with M = 3m this gives P_k(m) ⊆ W_k(m) for m = 5, 7 and every k (`Gaps.lean`) | Section 5, T-0017 gap 3 |
| `edge_proj`, `edge_proj_3m`, `Praw_sub_walks`, `Praw_sub_walks_5_gen`, `Praw_sub_walks_7_gen` | if m >= 2, m ∣ M and 2 ∣ M implies 2 ∣ m, every edge of E(M) reduces mod m to an edge of E(m); with M = 3m, Praw m k ⊆ walksAux (E m) k for every m >= 2 and every k; the m = 5, 7 cases rederived (`Proj.lean`); negative control `checks/WrongProj.lean`: E(10) does not reduce into E(5) | Section 5 for every m, T-0021 |
| `walk4_inv`, `walk4_of_edges`, `step_rule`, `family_proj` | a walk with four edges is five residues whose consecutive pairs are edges; an edge (r, t) of E(M) with r ≡ 0 and t ≡ p - 1 (mod m) is a step by p = lpf (gcd (r, M)); for p >= 5 with p % 3 = 2, m >= p + 2, M odd, m ∣ M and 3 p ∣ M, the window (0, p - 1, p + 1, 0, p - 1) is not the reduction mod m of any walk of E(M) with four edges (`FamilyProj.lean`, T-0049; p not assumed prime) | claim 18 of `admissible/NOTE.md`, Section 5 |
| `bezout`, `crt_zero_neg_one`, `split` | Bezout over the integers; for coprime A, B some r < A B has A ∣ r and B ∣ r + 1; every M > 0 is A B with A ∣ m ^ k, B prime to m and A prime to B (`FamilyConverse.lean`, T-0052) | Chinese remainder step of claim 20 |
| `family_conv`, `conv_three`, `conv_lpf`, `family_iff` | for p prime, p >= 5, p % 3 = 2, m >= p + 2, M odd, 3 ∣ M, m ∣ M: the window (0, p - 1, p + 1, 0, p - 1) is the reduction mod m of a walk of E(M) with four edges if and only if m % 3 ≠ 0, p < lpf m and M % p ≠ 0; the walk is (r0, r1, r2, r0, r1); examples M = 195 and M = 7,605 = 3^2 · 5 · 13^2; negative control `checks/WrongFamilyConv.lean` (p ∤ M dropped) | claim 20 of `admissible/NOTE.md`, Section 5 |
| `family_a_excluded`, `family_a_forced`, `family_g_excluded`, `step_rule_a`, `family_g_proj`, `family_a_proj` | at a residue a with gcd (a, m) ≠ 1 and m >= p + 2, p >= 5 (prime or not): for p % 3 = 2 the window (a, a + p - 1, a + p + 1, a, a + p - 1) mod m never occurs on the orbit; for 3 ∣ m the window g = (a, a + p - 1, a - 2, a, a + p - 1) never occurs, and for M odd with m ∣ M and p ∣ M it is not the reduction mod m of a walk of E(M) with four edges; for p % 3 = 2, M odd, m ∣ M and 3 p ∣ M the same holds for the first window (`FamilyG.lean`, T-0060, T-0064); `walk165` and `walk195_a` show (11, 17, 9, 11, 17) is a walk of E(165) and (26, 36, 38, 26, 36) one of E(195); negative control `checks/WrongFamilyG.lean` (p ∣ M dropped, both statements) | claims 24, 26, 27, 29 of `admissible/NOTE.md`, Proposition 7f |
| `crt_gen`, `setup`, `step_p_edge`, `step_3_edge`, `step_unit_edge`, `family_a_mem`, `family_g_mem`, `family_a_mem_lcm`, `family_g_mem_lcm` | for M odd with m ∣ M, 3 ∣ M and p ∤ M (p prime), both windows of Proposition 7f are reductions of a closed one-vertex cycle of E(M) under the sufficient conditions of claims 25 and 30 (`FamilyMem.lean`, T-0067); negative control `checks/WrongFamilyMem.lean` | claim 32 of `admissible/NOTE.md` |
| `step_small`, `first_small`, `first_three`, `class_neg_p`, `step_neg_p`, `family_a_iff`, `family_g_iff`, `family_a_iff_lcm`, `family_g_iff_lcm` | every edge of E(M) (M odd, m ∣ M) from a vertex r ≡ x (mod m) with gcd (x, m) >= 2 is a step by an odd q <= lpf (gcd (x, m)); hence for M odd with m ∣ M and 3 ∣ M, p prime, p >= 5, m >= p + 2 and gcd (a, m) >= 2, each window of Proposition 7f lies in P_4^M(m) if and only if the criterion of claim 30 (p % 3 = 2) or claim 25 (p % 3 = 1, 3 ∣ m) holds (`FamilyIff.lean`, T-0069); examples h_{11,13}(65) and g_{7,104}(195) at M = 195; negative control `checks/WrongFamilyIff.lean` (gcd (a + p + 1, m) = 1 dropped) | claim 33 of `admissible/NOTE.md`, Proposition 7f |
| `walk195`, `family_proj_needs_p` | (26, 36, 38, 104, 114) is a walk of E(195) reducing mod 13 to (0, 10, 12, 0, 10), so p ∣ M cannot be dropped; negative control `checks/WrongFamilyProj.lean` | T-0049 |
| `family_lpf`, `family_two`, `family_step`, `family_excluded`, `family_forced` | for p >= 5 with p % 3 = 2 and m >= p + 2 (p prime or not): c k ≡ 0 and c (k+1) ≡ p - 1 (mod m) force c (k+2) ≡ p + 1, and then c (k+3) ≡ 0, c (k+4) ≡ p - 1 cannot both hold; the p = 5 case is recovered as an example, the p = 11, m = 13 case of T-0036 too; a `decide` example shows why p % 3 = 2 is needed (n = 77, p = 7, m = 11); negative control `checks/WrongFamily.lean` drops p % 3 = 2 (`Family.lean`) | Proposition 7e, T-0039 |
| `missing_sound` (strengthened) | for the rows (33, 1), (39, 1), (45, 1), (7, 2) the theorems `observed_m_k` now state `∀ w, (w ∈ B ∧ w not observed) ↔ w ∈ L`, which includes L ⊆ B | Section 7, T-0017 minor gap |

`E m` (`RowlandMod15/General.lean`) is the Lean form of `candidate_edges` in
`families/window_coverage.py`; `checks/compare_edges.py` confirms that the two agree, as
sets and with no repeated pair in the Lean list, for every odd m <= 105 (122,336 edges in
all), and that the sizes match `onestep/check_onestep.py`. Distinctness is checked through `nodupB` on numeric codes
(`nodup_of_code`), which the kernel evaluates far more cheaply than `List.Nodup` itself. For the
larger lists even that is too costly (5 to 6 GB), so T-0012 and T-0013 use structure instead:
E(105) is distinct because each of its 105 successor lists is (`E_nodup`); `P2 m` collects each
numeric code once in a single pass over `Praw m 1` and is proved to have the same members
(`dedupBy_spec`, sound for any code because the kernel checks that decoding inverts it); and
walk lists inherit distinctness from the edge list (`walksAux_nodup`). The file `Distinct.lean`
compiles with peak memory about 1.4 GB, `Walks.lean` about 0.7 GB (measured on 2 December 2026;
`General.lean`, from T-0010, peaks near 2.2 GB). With these, every bound size in the STATUS.md
table (214, 305, 306, 214, 640, 1,198) is proved-lean. The distinct counts 968 and 1,689 of
P_2(11) and P_2(13) are still computed only (`checks/compare_sharpen.py`): the same method
needs about 5 GB for them.

`checks/compare_w2.py` confirms that the Lean list W2 is the same set as the 157 triples
built in `verify.py`. Since T-0014 the lower bound of Theorem 5 (every triple occurs by
state 2,866) is proved-lean as well, and since T-0015 its minimality (`theorem5_minimal`:
(14, 2, 5) is not a window c k, c (k+1), c (k+2) for k <= 2863), so Theorem 5 is
proved-lean in full.

Closed rows and least states (T-0015). `CoverData.lean` adds, by an elaboration-time command
like the one of T-0014, the literal list `resL` of c 1, ..., c 2866 mod 135135 (every modulus
of Theorems 6 and 7 divides 135135 = 27 * 5 * 7 * 11 * 13) and, for each row, one witness
index per walk. Nothing about these data is trusted: `CoverBridge.lean` checks in the kernel
that `resL` equals the replayed states mod 135135 (`resL_check`, so entry i is c (i + 1) mod m,
`resL_mod`), and `Windows.lean` proves the checker `coverOK` sound: every walk of W is the
window at its witness index, and the last allowed window does not occur before it
(`cover_sound`). With the upper bound this gives `row_closed`: for each row (m, k) closed at
state N, the mod m windows of k + 1 consecutive states are exactly W, every walk occurs by
state N (`Covered m k N W`), and not every walk occurs by state N - 1. The 13 rows of
Theorem 6 are `closed_m_k` and Theorem 7 is `theorem7_closed` (in `CoverageA.lean`,
`CoverageB.lean`, `CoverageC.lean`). Measured peaks on 2 December 2026: 2.0, 2.9 and 2.5 GB,
under 40 seconds in all. The window list `wins` tests the length of each window rather than of
the remaining list; the first version, which did the latter, made the kernel quadratic and
pushed one module past 4 GB. Also, a literal such as c (2863 + 1) must be rewritten to c 2864
explicitly (`theorem5_minimal`): letting Lean unify the two by unfolding `c` makes it evaluate
the orbit and fail. Negative controls: `WrongCoverEarly.lean` (row (3, 1) claimed closed at
state 13), `WrongCoverLate.lean` (claimed least state 15 instead of 14), `WrongWitness.lean`
(witness indices that miss), `WrongResidues.lean` (one wrong residue); `checks/Cover.lean`
is the positive control.

Observed sets of the open rows (T-0016). `ObsData.lean` adds, at elaboration time, the bit
mask `obsmask_m_k` (bit `encR m v` set for each window v of the prefix) and the list
`obsL_m_k` of observed walks for each open row; the kernel checks that they equal `maskOf`
and `obsList` of the kernel-checked windows `winsR m k` (all six moduli divide 135135, so
`resL` of T-0015 serves). `observed_iff` needs no witnesses: a set bit gives a window with the
same code, and `encR` is injective on lists of length k + 1 with entries below m (checked for
the walks of the bound by `obs_B_m_k`). Measured peaks on 2 December 2026: `ObsA` 2.1 GB,
`ObsB` 2.6 GB, `ObsC` 1.6 GB. A first version checked one witness index per observed walk, as
in T-0015, and exceeded 6 GB for the 688 edges mod 105. Negative controls: `WrongObsMissing.lean`
(the missing edge (23, 15) mod 33 claimed observed) and `WrongObsCount.lean` (689 edges mod
105); `checks/Obs.lean` is the positive control.

How the certified prefix is replayed (T-0014). `checks/gen_prefix.py` translates
`certificate.json` into `RowlandMod15/PrefixData.lean`: two lists of big natural numbers,
each packing 400 numbers (an 8-bit length, then the number), because the Lean elaborator
times out on a literal with tens of thousands of numerals; CI regenerates the file and
fails if it differs. The command `define_literal_prefix` (`PrefixTerms.lean`) decodes them
at elaboration time and adds `certTree` (the Lucas certificates as a binary tree, so that a
factor's certificate is found by index in about 12 steps), `prefixSteps` and `w2Witness`
(for each triple of W2, the index of a window equal to it) as literal terms; the kernel
type-checks them like any definition, and nothing about the decoder is trusted. The kernel
then evaluates the Boolean checkers `treeOK`, `stepsOK` and `witnessOK` with `decide +kernel`
(no `native_decide`), and `Replay.lean` proves them sound: `tree_prime` (every certificate in
a checked tree proves a prime, by strong induction on n), `stepOK_lpf` (a small step is
checked by trial division; a factorization step by `lpf_of_fac`), `states_eq` and
`witnessOK_sound`. Modular powers use `powMod` (repeated squaring, `powMod_eq`). To keep
memory down the check is split over 16 subtrees and three segments of 1,000 steps, in three
modules; measured peaks on 2 December 2026: `PrefixTreeA` 3.2 GB, `PrefixTreeB` 3.2 GB,
`PrefixSteps` 2.6 GB (about 1.1 GB of each is the `import Lean` that the command needs),
about 2 minutes in all. Negative controls: `WrongStep.lean` (step certificate 7 for 21),
`WrongLucas.lean` (a Lucas certificate for 15 with a correct factorization of 14),
`WrongFactor.lean` (a certificate for 7 with 6 = 2 * 3^2); `checks/Prefix.lean` is the
matching positive control.

Deviation from the T-0008 acceptance text: Mathlib is not used, because the Lean core
suffices and a Mathlib build would need its binary cache in CI. Only Lean is pinned.

A `decide` check confirms the first twelve states 5, 9, 11, 21, 23, 45, 47, 93, 95, 99, 101, 201,
matching `verify.py`.

Run `bash checks/run.sh`. It builds the library, rejects `sorry`, `admit` and
`native_decide`, compares `#print axioms` with `checks/axioms.expected` (only `propext`
and `Quot.sound`, plus `Classical.choice` from `simp` in `theorem5_upper`, `edge_mem_E`, `window_mem`, `theorem7_upper`, the `row_*_upper` theorems, the T-0015 and T-0016 theorems, `walks_proj`, `edge_proj`, `edge_proj_3m` and `Praw_sub_walks*`; `missing_sound` uses only `propext`), cross-checks W2,
cross-checks E(m) for odd m <= 105, and requires every false variant in `checks/Wrong*.lean` to fail
(`WrongE.lean`: |E(5)| = 17; `WrongE2.lean`: (0, 4) is not in E(5); `WrongT25.lean`: the window
(0, 4, 1) of states 5, 9, 11 lies outside T25; `WrongP7.lean`: the window (5, 2, 4) mod 7 lies outside P_2(7);
`WrongP2.lean`: |P2 7| = 213; `WrongE105.lean`: the per-row check accepts a repeated successor;
`WrongW3.lean`: |W_3(15)| = 639; `WrongGaps.lean`: (0, 4, 2) is not in W_2(5); `WrongGaps2.lean`: W_2(5) minus T25 has only two walks; the T-0015 and T-0016 controls are listed above).
`checks/compare_sharpen.py` confirms that the Lean list `P2 m` (T-0012) equals `projected(m, 2)` of
`families/sharpen_mod3.py` for m = 5, 7, 11, 13.
