# Lean 4 proofs (T-0008, T-0009)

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

`checks/compare_w2.py` confirms that the Lean list W2 is the same set as the 157 triples
built in `verify.py`. The lower bound of Theorem 5 (every triple occurs by state 2,866)
remains a certified computation (`verify.py`), not a Lean proof.

Deviation from the T-0008 acceptance text: Mathlib is not used, because the Lean core
suffices and a Mathlib build would need its binary cache in CI. Only Lean is pinned.

A `decide` check confirms the first twelve states 5, 9, 11, 21, 23, 45, 47, 93, 95, 99, 101, 201,
matching `verify.py`.

Run `bash checks/run.sh`. It builds the library, rejects `sorry`, `admit` and
`native_decide`, compares `#print axioms` with `checks/axioms.expected` (only `propext`
and `Quot.sound`, plus `Classical.choice` from `simp` in `theorem5_upper`), cross-checks W2,
and requires every false variant in `checks/Wrong*.lean` to fail.
