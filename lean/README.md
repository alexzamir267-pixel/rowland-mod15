# Lean 4 proofs (T-0008 to T-0011)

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
| `row_5_2_upper`, `row_7_2_upper` | every window of three states mod 5 (mod 7) lies in `Praw 5 1` (`Praw 7 1`), with 63 (214) distinct elements [computed] | (5, 2) and (7, 2) rows |

`E m` (`RowlandMod15/General.lean`) is the Lean form of `candidate_edges` in
`families/window_coverage.py`; `checks/compare_edges.py` confirms that the two agree, as
sets and with no repeated pair in the Lean list, for every odd m <= 105 (122,336 edges in
all), and that the sizes match `onestep/check_onestep.py`. The Nodup half of the size
statement is not kernel-checked for m = 105, nor are the distinct counts of `Praw`: the kernel
needs 5 to 6 GB for them. Distinctness elsewhere is checked through `nodupB` on numeric codes
(`nodup_of_code`), which the kernel evaluates far more cheaply than `List.Nodup` itself.

`checks/compare_w2.py` confirms that the Lean list W2 is the same set as the 157 triples
built in `verify.py`. The lower bound of Theorem 5 (every triple occurs by state 2,866)
remains a certified computation (`verify.py`), not a Lean proof.

Deviation from the T-0008 acceptance text: Mathlib is not used, because the Lean core
suffices and a Mathlib build would need its binary cache in CI. Only Lean is pinned.

A `decide` check confirms the first twelve states 5, 9, 11, 21, 23, 45, 47, 93, 95, 99, 101, 201,
matching `verify.py`.

Run `bash checks/run.sh`. It builds the library, rejects `sorry`, `admit` and
`native_decide`, compares `#print axioms` with `checks/axioms.expected` (only `propext`
and `Quot.sound`, plus `Classical.choice` from `simp` in `theorem5_upper`, `edge_mem_E`, `window_mem`, `theorem7_upper` and the `row_*_upper` theorems), cross-checks W2,
cross-checks E(m) for odd m <= 105, and requires every false variant in `checks/Wrong*.lean` to fail
(`WrongE.lean`: |E(5)| = 17; `WrongE2.lean`: (0, 4) is not in E(5); `WrongT25.lean`: the window
(0, 4, 1) of states 5, 9, 11 lies outside T25; `WrongP7.lean`: the window (5, 2, 4) mod 7 lies outside P_2(7)).
`checks/compare_sharpen.py` confirms that the Lean P_2(m) equals `projected(m, 2)` of
`families/sharpen_mod3.py` for m = 5, 7, 11, 13.
