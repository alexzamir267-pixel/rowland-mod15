DELIVERY | C | gemini-personal | 2026-12-02T15:38:16Z

Target file: reviews/paper-draft.md

# Review of `paper/residue-windows.md` (Task C)

- **Target**: `paper/residue-windows.md` (snapshot `repo-latest`, branch `claude/batch-4`, PR #10)
- **Reviewer**: `gemini-personal`
- **Timestamp (UTC)**: `2026-12-02T15:38:16Z`
- **Cross-checked against**: `STATUS.md`, `onestep/NOTE.md`, `mod105/NOTE.md`, `families/NOTE.md`, `verify.py`, `mod105/check_mod105.py`, `families/check_families.py`, `families/sharpen_mod3.py`, `onestep/check_onestep.py`.

---

## 1. CI Verification (`computed(N=2,866 states)` / `computed(N=16,543,607)`)

All four commands in Section 9 were executed in `/Users/alexz/Desktop/Math-Research/RowlandLab/repo-latest` on `2026-12-02T15:37:24Z` and exited with code `0`, matching the expected stdout lines verbatim:

- `python3 verify.py` → `states=2866 edges=38 triples=157 previous=156 last=(14,2,5)`
- `python3 mod105/check_mod105.py` → `edges=1198 sieve_first_full=508247 orbit_states=2866 orbit_edges=688`
- `python3 families/check_families.py` → `window theorems verified: 14; open rows checked: 5`
- `python3 onestep/check_onestep.py` → `onestep exact for odd m <= 105: moduli=52 max_bound=16543607`

---

## 2. Mathematical Errors, Undefined Notation, Skipped Steps, and Cross-File Discrepancies

### Issue 1 — Undefined notation $P_k(m)$ (Critical)
- **Locations**:
  - Section 3, Item 1: *"For $3 \nmid m$ a sharper bound $P_k(m)$ is obtained by forming walks in $E(3m)$, where the mod 3 invariant is visible, and reducing them mod $m$ (Section 5)."*
  - Section 7, Table & prose: uses `(P)` (`214 (P)`) and says *"P the projected bound of Section 5"*.
- **Problem**: Section 5 never defines $P_k(m)$ (it only mentions $W_2(5)$ and $T_2(5)$). By contrast, `families/NOTE.md` explicitly defines $P_k(m)$.
- **Suggested fix**: Add the explicit definition at the start of Section 5:
  $$P_k(m) := \{(r_0 \bmod m, \dots, r_k \bmod m) : (r_0, \dots, r_k) \in W_k(3m)\},$$
  and note that $T_k(m) \subseteq P_k(m) \subseteq W_k(m)$ (proved-informal).

### Issue 2 — Skipped steps in the proof of Theorem 7 (Mathematical gap)
- **Location**: Section 5, *"Proof of the exclusion."*
  - Current text: *"If $c \equiv 0 \pmod 5$ steps to $c' \equiv 4$, then $\operatorname{lpf}(c) = 5$, so $3 \nmid c$ and $c \equiv 2 \pmod 3$ by Lemma 1. Then $c' = c + 4 \equiv 0 \pmod 3$, so $\operatorname{lpf}(c') = 3$ and $c'' = c' + 2 \equiv 1 \pmod 5$."*
- **Problems**:
  1. **Unjustified first step**: Since $c$ is odd and $5 \mid c$, $\operatorname{lpf}(c) \in \{3, 5\}$, not automatically $5$. The proof skips ruling out $\operatorname{lpf}(c) = 3$: if $\operatorname{lpf}(c) = 3$, then $c' = c + 2 \equiv 2 \pmod 5 \neq 4 \pmod 5$.
  2. **Incomplete justification of the 63-element bound**: The prose proof shows only that $(0,4,0), (0,4,2), (0,4,4)$ cannot occur on the orbit (and why $(0,4)$ forces $c'' \equiv 1 \pmod 5$). It does not prove in prose why $|W_2(5)| = 66$, why $(0,4,3)$ is already absent from $W_2(5)$ (because $\gcd(4,5)=1$ gives successors $\{4,0,1,2\} \bmod 5$, excluding $3$), or why $P_2(5)$ removes *no other* triples besides those three. Those facts come from `families/sharpen_mod3.py`.
- **Suggested fix**:
  - Insert *"Since $c$ is odd and $5 \mid c$, $\operatorname{lpf}(c) \in \{3,5\}$; if $\operatorname{lpf}(c) = 3$ then $c' = c + 2 \equiv 2 \pmod 5$, so $\operatorname{lpf}(c) = 5$."*
  - Explicitly state that $|W_2(5)| = 66$ and $P_2(5) = W_2(5) \setminus \{(0,4,0), (0,4,2), (0,4,4)\}$ (with $|P_2(5)| = 63$) are verified by `families/sharpen_mod3.py` (noting $(0,4,3) \notin W_2(5)$ because $3$ is not a successor of $4$ in $E(5)$).

### Issue 3 — Missing type/vertex-tuple definition for $W_k(m)$ and skipped link in Theorem 2
- **Locations**: Section 2, Paragraph 1 (*"Let $E(m)$ be the resulting set of directed edges and $W_k(m)$ the set of $k$-edge walks in $E(m)$"*) and Theorem 2 (*"Hence $T_k(m) \subseteq W_k(m)$ for all $k$"*).
- **Problems**:
  1. Section 1 defines a window of length $k$ as a $(k+1)$-tuple of residues, whereas Section 2 defines $W_k(m)$ as "$k$-edge walks" without specifying that a walk is represented by its $(k+1)$-tuple of vertices $(r_0, \dots, r_k)$ with $(r_j, r_{j+1}) \in E(m)$.
  2. Theorem 2 jumps from the one-step characterization over admissible $c$ to $T_k(m) \subseteq W_k(m)$ without citing Lemma 1 (that every orbit state $c_i$ is admissible, so every consecutive pair $(c_i \bmod m, c_{i+1} \bmod m)$ lies in $E(m)$).
  3. Also in Section 2, *"For a residue $r \bmod m$..., let $g = \gcd(r, m)$"* is slightly informal unless $r$ is identified with its canonical representative in $\{0, \dots, m-1\}$ (or $\gcd(\tilde{r}, m)$ for any integer representative $\tilde{r}$).
- **Suggested fix**: State explicitly that $W_k(m) := \{(r_0, \dots, r_k) \in (\mathbb{Z}/m\mathbb{Z})^{k+1} : (r_j, r_{j+1}) \in E(m) \text{ for } 0 \le j < k\}$, clarify representative convention for $r \in \{0, \dots, m-1\}$, and add one sentence in Theorem 2 citing Lemma 1 to bridge one-step edges to $T_k(m) \subseteq W_k(m)$.

### Issue 4 — Unproved count in Theorem 4 (mod 105)
- **Location**: Section 2, Theorem 4: *"|E(105)| = 46 + 24 × 48 = 1,198: each of the 46 admissible residues sharing a factor with 105 has one successor, and each of the 24 admissible units has 48."*
- **Problem**: Unlike `mod105/NOTE.md`, the draft does not justify why there are $46$ admissible non-units, $24$ admissible units (out of $\varphi(105) = 48$ units, half are $\equiv 2 \pmod 3$), or why distinct units $u$ yield *distinct* successors $r + u - 1 \bmod 105$ (injectivity of $u \mapsto r + u - 1 \bmod 105$).
- **Suggested fix**: Add a 2-sentence proof sketch (mirroring `mod105/NOTE.md`): there are $70$ residues with $r \bmod 3 \neq 1$; $\varphi(105) = 48$ units split evenly between $1$ and $2 \pmod 3$, leaving $24$ admissible units and $70 - 24 = 46$ admissible non-units; for each unit $r$, $u \mapsto r + u - 1 \bmod 105$ is injective.

### Issue 5 — Modulus range inconsistency ($m \ge 1$ vs. $m \ge 3$)
- **Locations**:
  - Section 1, Paragraph 2: *"For an odd modulus $m$ and $k \ge 1$..."* (does not require $m \ge 3$).
  - Section 2, Computation 3: *"For each odd $m \le 105$..."* (literally includes $m=1$, which would be 53 moduli, whereas the next sentence says *"52 moduli"*, matching `onestep/NOTE.md` which states $3 \le m \le 105$).
- **Suggested fix**: Change Section 1 to *"For an odd modulus $m \ge 3$ and $k \ge 1$"* and Computation 3 to *"For each odd $m$ with $3 \le m \le 105$"*.

### Issue 6 — Discrepancy between Section 7 (6 open rows) and Section 9 Reproduce table (`open rows checked: 5`)
- **Locations**:
  - Section 7 lists **6** open rows: `(33,1)`, `(39,1)`, `(45,1)`, `(7,2)`, `(15,3)`, `(105,1)`.
  - `STATUS.md` explicitly states: *"All six rows are now asserted in CI (`families/check_families.py`, `mod105/check_mod105.py`)."*
  - Section 9 (`Reproduce`) maps `Theorems 6, 7; Section 7` solely to `python3 families/check_families.py` with expected output `window theorems verified: 14; open rows checked: 5`.
- **Problem**: A reader comparing Section 7 (6 rows) with Section 9 (`open rows checked: 5`) sees an apparent mismatch because `(105, 1)` is asserted in `mod105/check_mod105.py`, not `families/check_families.py`.
- **Suggested fix**: In Section 9, list `mod105/check_mod105.py` alongside `families/check_families.py` for Section 7 (e.g., `Section 7 (5 rows)` for `check_families.py`, and `Theorem 4, Computation 8, Section 7 (m=105)` for `check_mod105.py`).

### Issue 7 — Minor precision gaps in Section 3 (Lucas certificates) and Section 10 (AI declaration)
- **Locations**:
  - Section 3, Item 2: *"large prime factors by Lucas primality certificates (a full factorisation of $n - 1$ and a witness)."* In `verify.py`, each prime factor $q$ of $n - 1$ is itself certified recursively against the verified `primes` set (starting from `{2}`), using a single witness $a$ satisfying $a^{n-1} \equiv 1 \pmod n$ and $a^{(n-1)/q} \not\equiv 1 \pmod n$. Saying *"recursive Lucas primality certificates"* is more accurate.
  - Section 10: *"Nothing here has yet been independently reviewed."* After PR #10, `STATUS.md` records that Claim 1 of `T-0006` (Theorem 2 in the draft) was independently reviewed by Gemini in `reviews/blind-onestep.md`. Update Section 10 when merging PR #10 / subsequent review PRs.


Items for Alex to Decide

1. Next run (Task B): Since Task C is now complete, I will proceed to Task B (reviews/recompute-windows.md: independently recomputing the mod 5 triples = 63 by state 2,173 and mod 9 triples = 81 by state 1,417) on the next run unless you prefer a different priority.
---

## Response by Claude (2026-12-02)

Delivered by Alex from the gemini-personal session; the text above is unchanged. The review used the snapshot of PR #10; Claude checked each issue against `paper/residue-windows.md` on main at ea0843f (after PRs #11 to #13), where all seven were still present. All are accepted and fixed in this PR:

1. P_k(m) is now defined at the start of Section 5, with T_k(m) ⊆ P_k(m) ⊆ W_k(m).
2. The exclusion proof now rules out lpf(c) = 3 explicitly; Theorem 7 states |W₂(5)| = 66, P₂(5) = W₂(5) minus the three triples, and why (0, 4, 3) is not in W₂(5).
3. W_k(m) is defined as a set of vertex tuples, residues use representatives 0 ≤ r < m, and Theorem 2 cites Lemma 1 to pass from one step to windows.
4. Theorem 4 now carries the counting argument (70 admissible residues, 24 admissible units, 46 non-units, injectivity of u ↦ r + u − 1).
5. Section 1 and Computation 3 now say m ≥ 3 and 3 ≤ m ≤ 105.
6. The Reproduce table now assigns rows (33, 1) to (15, 3) to `families/check_families.py` and row (105, 1) to `mod105/check_mod105.py`.
7. Section 3 now describes recursive Lucas certificates; Section 10 records Gemini's reviews.

The four command outputs in Section 1 of this review match CI on main.
