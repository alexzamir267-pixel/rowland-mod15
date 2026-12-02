# Lean 4 proofs (T-0008 to T-0014)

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
state 2,866) is proved-lean as well, so Theorem 5 is proved-lean apart from minimality (that
(14, 2, 5) does not occur before state 2,866 is still computed by `verify.py`).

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
and `Quot.sound`, plus `Classical.choice` from `simp` in `theorem5_upper`, `edge_mem_E`, `window_mem`, `theorem7_upper` and the `row_*_upper` theorems), cross-checks W2,
cross-checks E(m) for odd m <= 105, and requires every false variant in `checks/Wrong*.lean` to fail
(`WrongE.lean`: |E(5)| = 17; `WrongE2.lean`: (0, 4) is not in E(5); `WrongT25.lean`: the window
(0, 4, 1) of states 5, 9, 11 lies outside T25; `WrongP7.lean`: the window (5, 2, 4) mod 7 lies outside P_2(7);
`WrongP2.lean`: |P2 7| = 213; `WrongE105.lean`: the per-row check accepts a repeated successor;
`WrongW3.lean`: |W_3(15)| = 639).
`checks/compare_sharpen.py` confirms that the Lean list `P2 m` (T-0012) equals `projected(m, 2)` of
`families/sharpen_mod3.py` for m = 5, 7, 11, 13.
