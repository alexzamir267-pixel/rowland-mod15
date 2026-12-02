# T-0007 independent review

Reviewed 2026-12-02. Batch 3 head: `d505ae6f0dac4b9d73dec91c93c192d715d72f01`.
Paper and checkers reviewed on main at `21753a82dfa967c357c83d642c71433146242ffb`, including the revised paper from PR #14.

The C++ implementation was written and run before opening the upstream Python checker or the full table. The task and earlier handoffs already exposed selected headline numbers, so the computation was independent and only partially blind.

## T-0006 verdicts

- **Claim 1: accept [proved-informal].** The inclusion follows because a smaller prime shared by c and m would contradict the definition of the least prime dividing their gcd. For the reverse inclusion, use the prescribed source residue r modulo m. If the designated prime p is the least prime dividing gcd(r,m), divisibility by p is automatic; if p is smaller and p does not divide m, impose divisibility separately modulo p. Exclude each smaller prime not dividing m, with the oddness condition handling 2. Smaller primes dividing m are already excluded by r. For 3 not dividing m and p > 3 choose 2 modulo 3; for p = 3 the divisibility condition gives 0. When 3 divides m, the source restriction gives the required residue directly. Keep each prime modulus as a single compatible CRT condition. For a unit source, choose an odd prime P > m in the given unit class and then an odd prime Q > P in the complementary class. If needed, impose the mod-3 residues 2 and 1 on P and Q respectively by CRT before Dirichlet. The product has the required source and least factor.
- **Claim 2: accept [computed(N=16543607)].** An odd-only least-factor sieve and a separate dense edge-marking program recomputed the least full-coverage integer for each of the 52 moduli. The program enumerates the admissible integers in increasing order and checks the membership of every edge encountered before each row closes. Every count and least bound matches the note and the existing CI checker's expectations. The last row to close is m = 101, with 10,025 edges at 16,543,607. The m = 105 row has 1,198 edges and closes at 508,247. The scan rejects an insufficient upper bound.

## T-0005 paper verdicts

| Statement | Verdict and check |
|---|---|
| Lemma 1 [proved-lean] | Accept. Parity follows from odd least factors, residue 0 advances to 2, and residue 2 advances to 2 or 0. The pinned main CI compiled the Lean statement. |
| Theorem 2 [proved-informal], inclusion [proved-lean] | Accept. Claim 1 above checks exactness over admissible starts. The Lean membership statement supplies the inclusion; it does not supply the Dirichlet converse. |
| Computation 3 [computed(N=16543607)] | Accept. All displayed examples and the maximum agree with the independent CSV. |
| Theorem 4 [proved-informal; proved-lean count] | Accept. The 70 allowed source residues split into 24 units and 46 nonunits, and translating the 48 unit labels gives distinct targets. The independent count and the CI result agree. |
| Theorem 5 [computed(N=2866); proved-lean upper bound] | Accept. `python3 verify.py` returns 38 edges, 157 triples, 156 on the preceding prefix, and last triple (14, 2, 5). |
| Theorem 6 [computed(N=2866); proved-lean upper bounds] | Accept. All thirteen size and first-state pairs match the Python checker's assertions. |
| Theorem 7 [computed(N=2866); proved-lean upper bound] | Accept. The bounds are 66 and 63 and the first full state is 2173. The three-element set difference agrees with the script's candidate sets and the exclusion proof. The specific kernel results are the orbit exclusion, projected membership and projected count. |
| Proposition 7a [proved-lean] | Accept the orbit-to-projection inclusion and the two projected sizes. Correct the preceding sentence's annotation for the projection-to-base inclusion, which follows informally from Theorem 2 exactness applied to each lifted edge. The quoted Lean theorem proves only the first inclusion. |
| Computation 8 and Section 7 [computed(N=2866)] | The stated values match the Python run; the modulo-105 checker printed its orbit count without asserting it. The focused assertion in this branch enforces the count and prefix length. |
| Section 9, Lean stdout | The expected line omitted `E105_size, P2_7_size, row_15_3` after `row_7_2_upper`. The branch corrects the expected line to match `lean/checks/run.sh`. |

On the prose scope, arbitrary admissible starting integers can realize every candidate edge. A one-edge result about the fixed orbit can still use additional information about the orbit. The branch states this distinction and separates the informal projection argument from the Lean claim. All reviewed human-readable material is in English.

## Reproduce

```sh
c++ -O3 -std=c++17 -Wall -Wextra -Werror reviews/check_t0007.cpp -o /tmp/check_t0007
/tmp/check_t0007 > /tmp/T-0007-values.csv
diff -u reviews/T-0007-values.csv /tmp/T-0007-values.csv
python3 verify.py
python3 mod105/check_mod105.py
python3 families/check_families.py
python3 onestep/check_onestep.py
```

The merge commit's GitHub `verify` and `lean` jobs both completed successfully (run 46921957400). The review branch was checked locally for Python and C++.

## Integration on main after PR 20

The original verdicts above apply to the PR 14 snapshot. On the PR 20 baseline (`d4ed653ec3b06e727fb1a198fed7eec2278674b9`), T-0015 also proves minimality of Theorem 5 and the stated coverage and minimality of Theorems 6 and 7. T-0016 proves the observed counts in Computation 8 and Section 7. PR 19 already corrected the projection-to-base proof annotation, and the expected Lean output already lists the missing theorem names. The remaining checker change asserts that the 2,866-state orbit has 688 edges mod 105 [computed(N=2866)].
