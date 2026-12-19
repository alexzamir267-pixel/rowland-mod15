# Residue windows of the Rowland shortcut orbit for small moduli

Alex Zamir · draft of 18 December 2026, after repository release v2.0.0 (4 December 2026)

**Summary.** For the Rowland shortcut orbit 5, 9, 11, 21, 23, 45, … (OEIS A190894) and small odd moduli m, we determine which windows of consecutive residues mod m occur and when the last one first appears. One-step transitions mod m are exactly the edges of an explicit graph E(m) (Theorem 2); thirteen window sets are determined exactly with their first-coverage states, including the 157 triples mod 15 (Theorems 5 and 6); for moduli prime to 3 a projection from 3m sharpens the bound, giving the 63 triples mod 5 (Theorem 7); and a family of length-4 windows is excluded for every prime p ≡ 2 (mod 3) (Propositions 7b, 7c, 7e), with two more families and exact criteria for which projections keep them (Proposition 7f; independent review pending). The main theorems are checked by the Lean 4 kernel and every computation is replayed in continuous integration.

This note collects the results in this repository. Every claim carries a label: `proved-lean` (checked by the Lean 4 kernel; `lean/`), `proved-informal` (a proof written in prose, not machine-checked), `computed(N=...)` (an exact finite computation over the stated range), `conjecture`. No result here is claimed to be new; see Section 8.

## 1. Setting

Write lpf(n) for the least prime factor of an integer n ≥ 2. The *Rowland shortcut orbit* is

  c₁ = 5, c_{k+1} = c_k + lpf(c_k) − 1,

the least-prime-factor form [2] of Rowland's prime-generating recurrence [1]; it is OEIS A190894 [3]. Its first terms are 5, 9, 11, 21, 23, 45, 47. We call c_k the k-th *state*; the first 2,866 states are certified (Section 3).

For an odd modulus m ≥ 3 and k ≥ 1, a *window* of length k is a (k+1)-tuple (c_i mod m, …, c_{i+k} mod m) of consecutive residues. Let T_k(m) be the set of windows that ever occur on the orbit. The questions are: what is T_k(m), and at which state has every element of T_k(m) appeared?

**Lemma 1 (invariants)** [proved-lean; `lean/RowlandMod15/Basic.lean`, `lemma1`; first in `Rowland-Mod15.pdf`, Section 2]. Every state is odd, and every state is 0 or 2 modulo 3.

*Proof.* c₁ = 5 is odd and ≡ 2 (mod 3). An odd state has an odd least prime factor, so the increment is even. A multiple of 3 advances by 2 and becomes ≡ 2. A state ≡ 2 (mod 3) has least prime factor ≡ 1 or 2 (mod 3) and moves to residue 2 or 0. ∎

An integer c ≥ 5 that is odd with c mod 3 ∈ {0, 2} is called *admissible*.

## 2. The candidate graph E(m)

Residues mod m are represented by integers r with 0 ≤ r < m. For such r (with r mod 3 ≠ 1 when 3 | m), let g = gcd(r, m).

- If g = 1, the successors of r are r + u − 1 for every unit u mod m.
- If g > 1 and q₀ is the least prime dividing g, the successors are r + p − 1 for p = q₀ and every prime 3 ≤ p < q₀ with p ∤ m.

All sums are reduced mod m. Let E(m) be the resulting set of directed edges, and let W_k(m) be the set of k-edge walks in E(m), each written as its tuple of vertices:

W_k(m) = {(r₀, …, r_k) : (r_j, r_{j+1}) ∈ E(m) for 0 ≤ j < k}.

**Theorem 2 (exactness of one step)** [proved-informal; `onestep/NOTE.md`; the inclusion A(m) ⊆ E(m) and its consequence T_k(m) ⊆ W_k(m) are proved-lean for every m ≥ 1: `edge_mem_E` and `window_mem` in `lean/RowlandMod15/General.lean`]. For every odd m ≥ 3, the pairs (c mod m, (c + lpf(c) − 1) mod m) over all admissible c are exactly E(m). By Lemma 1 every orbit state is admissible, so each consecutive pair (c_i mod m, c_{i+1} mod m) lies in E(m); hence T_k(m) ⊆ W_k(m) for all k, and no bound built from single-step facts about one admissible term can be smaller than E(m).

The inclusion uses only Lemma 1 and divisibility; the converse uses the Chinese remainder theorem and Dirichlet's theorem on primes in progressions.

**Computation 3** [computed(N=16,543,607); `onestep/check_onestep.py`]. For each odd m with 3 ≤ m ≤ 105, admissible c ≤ N_m realise every edge of E(m), with N_m least; for example |E(15)| = 38 with N₁₅ = 2,291, |E(105)| = 1,198 with N₁₀₅ = 508,247, and the largest bound is N₁₀₁ = 16,543,607 (|E(101)| = 10,025). The full table of 52 moduli is in `onestep/NOTE.md`.

**Theorem 4 (count modulo 105)** [proved-informal; `mod105/NOTE.md`; proved-lean for the Lean list E(105): 1,198 entries, no repeats (`E105_size` in `lean/RowlandMod15/Distinct.lean`)]. |E(105)| = 46 + 24 × 48 = 1,198: each of the 46 admissible residues sharing a factor with 105 has one successor, and each of the 24 admissible units has 48. Here 70 residues satisfy r mod 3 ≠ 1; of the φ(105) = 48 units, half are ≡ 2 (mod 3), giving 24 admissible units and 70 − 24 = 46 admissible non-units; lpf of an odd c is not 2, so a non-unit's successor is fixed by the first of 3, 5, 7 dividing r; and for a unit r the map u ↦ r + u − 1 is injective, so its 48 successors are distinct.

## 3. Method

1. *Upper bound.* By Theorem 2, every orbit window lies in W_k(m). For 3 ∤ m a sharper bound P_k(m) is obtained by forming walks in E(3m), where the mod 3 invariant is visible, and reducing them mod m (Section 5).
2. *Lower bound.* The least prime factors of the first 2,865 states are certified in `certificate.json`: small factors by trial division, large prime factors by recursive Lucas primality certificates (a full factorisation of n − 1 whose prime factors are themselves certified, and a witness a with a^(n−1) ≡ 1 and a^((n−1)/q) ≢ 1 (mod n) for each prime q | n − 1). `verify.py` replays them and rebuilds the orbit up to state 2,866.
3. *Equality and first coverage.* When every element of the upper bound appears in the certified prefix, the window set is determined. The first-coverage index is the least n such that the windows within states 1…n already exhaust the bound; it is minimal by construction since the checker scans states in order.

## 4. Window theorems

**Theorem 5 (mod 15 triples)** [proved-lean: `theorem5` in `lean/RowlandMod15/Prefix.lean` (upper bound `theorem5_upper`; lower bound `theorem5_lower`, which replays the 2,866-state certificate in the Lean kernel, with Lucas's primality test `lucas` proved in `lean/RowlandMod15/Lucas.lean`); minimality `theorem5_minimal` in `lean/RowlandMod15/CoverageB.lean`; also `Rowland-Mod15.pdf`, `verify.py`]. T₂(15) has 157 elements, all present by state 2,866 and not before; the last triple to appear is (14, 2, 5).

**Theorem 6 (window coverage)** [proved-lean: for every row, `closed_m_k` in `lean/RowlandMod15/CoverageA.lean`, `CoverageB.lean` or `CoverageC.lean` (equality T_k(m) = W_k(m), coverage by the listed state, and minimality of that state), with the size theorem `row_m_k` in `lean/RowlandMod15/General.lean`; also computed(N=2,866 states) by `families/check_families.py`]. For each row, T_k(m) = W_k(m), and every window has appeared by the listed state, which is minimal.

| m | k | \|W_k(m)\| | all present by state |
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

The row (15, 2) is Theorem 5 recomputed by an independent program.

## 5. Sharpening for moduli prime to 3

When 3 ∤ m, a residue mod m cannot see the mod 3 invariant of Lemma 1. Define the projected bound

P_k(m) = {(r₀ mod m, …, r_k mod m) : (r₀, …, r_k) ∈ W_k(3m)}.

Every orbit window mod 3m lies in W_k(3m) (Theorem 2 for the modulus 3m), so T_k(m) ⊆ P_k(m) ⊆ W_k(m) [proved-lean; the first inclusion T_k(m) ⊆ P_k(m) is Proposition 7a; the second, P_k(m) ⊆ W_k(m), is proved-lean for every m ≥ 2 and every k (`Praw_sub_walks` in `lean/RowlandMod15/Proj.lean`, T-0021): every edge of E(3m) reduces mod m to an edge of E(m) (`edge_proj_3m`), and walks of E(3m) then reduce to walks of E(m) (`walks_proj`). More generally `edge_proj` proves that E(M) reduces into E(m) whenever m ∣ M and M/m is odd; for M = 2m this fails (the edge (0, 1) of E(10), a step by p = 2, is not an edge of E(5)); the statements were audited blind by Gemini (T-0026, `reviews/T-0026.md`)].

**Theorem 7** [proved-lean: `theorem7_closed` in `lean/RowlandMod15/CoverageC.lean` (equality with the 63 walks of `T25`, coverage by state 2,173 and minimality), with the upper bound `theorem7_upper` and size `T25_size` in `lean/RowlandMod15/General.lean`; also computed(N=2,866 states) by `families/sharpen_mod3.py`, `families/check_families.py`]. T₂(5) has exactly 63 elements, all present by state 2,173 and not before. |W₂(5)| = 66 and P₂(5) = W₂(5) \ {(0, 4, 0), (0, 4, 2), (0, 4, 4)}, so |P₂(5)| = 63 [computed: `families/sharpen_mod3.py`; proved-lean: |P₂(5)| = 63 (`P2_5_size`), |T25| = 63 and |W₂(5)| = 66 (`T25_size`), W₂(5) without repeats and W₂(5) \ T25 = {(0, 4, 0), (0, 4, 2), (0, 4, 4)} (`W2_5_diff_T25`), P₂(5) = T25 as sets (`P2_5_eq_T25`), both in `lean/RowlandMod15/Gaps.lean`]. The triple (0, 4, 3) is not in W₂(5) at all [proved-lean: `not_mem_W2_5_043`], because 4 is a unit mod 5 and its successors are 4 + u − 1 ∈ {4, 0, 1, 2}.

*Proof of the exclusion* [proved-lean; `lean/RowlandMod15/Basic.lean`, `theorem7`: c_k ≡ 0 and c_{k+1} ≡ 4 imply c_{k+2} ≡ 1 (mod 5)]. Let c ≡ 0 (mod 5) step to c' ≡ 4. Since c is odd and 5 | c, lpf(c) ∈ {3, 5}; if lpf(c) = 3 then c' = c + 2 ≡ 2 (mod 5), so lpf(c) = 5. Hence 3 ∤ c and c ≡ 2 (mod 3) by Lemma 1. Then c' = c + 4 ≡ 0 (mod 3), so lpf(c') = 3 and c'' = c' + 2 ≡ 1 (mod 5). ∎

Theorem 2 shows that each candidate edge occurs for some admissible integer. The exclusion uses information about two consecutive steps on the fixed orbit.

**Proposition 7a (projected bound)** [proved-lean: `window_mem_Praw`, `row_5_2_upper`, `row_7_2_upper` in `lean/RowlandMod15/Sharpen.lean`; sizes 63 and 214 proved-lean: `P2_5_size`, `P2_7_size` in `lean/RowlandMod15/Distinct.lean`; also computed in `families/sharpen_mod3.py`]. For every odd m ≥ 3 and k ≥ 1, every window of length k mod m is the reduction mod m of a walk with k edges in E(3m). The reductions P₂(5) and P₂(7) have 63 and 214 distinct elements, so they bound T₂(5) and T₂(7); the first also gives the upper bound of Theorem 7. The formal membership theorem uses the Lean edge-list definition for every positive m.

**Proposition 7b (a four-step exclusion mod 7)** [proved-lean: `prop7b` and `seven_forced` in `lean/RowlandMod15/Seven.lean`; computed: `lift/check_deep.py`; task T-0028; reviewed blind by Gemini, T-0029, `reviews/T-0029.md`]. No five consecutive states are ≡ (0, 4, 6, 0, 4) (mod 7). This window is a walk of E(7) and lies in P₄(7) as defined above (from M = 21), so the bound of this section does not exclude it; projecting the 4-edge walks of E(105) instead gives 6,447 windows, exactly P₄(7) \ {(0, 4, 6, 0, 4)} [computed]. For k ≤ 3 the projections from 21 and 105 agree (39, 214, 1,175), and for m = 5 (k ≤ 5) and m = 15 (k ≤ 4) modulus 105 gives nothing new [computed]. So a larger odd multiple of 3m can sharpen P_k(m), but in the rows of Sections 4 to 7 it does not.

**Proposition 7c (the same window for every modulus m ≥ 7)** [proved-lean: `window_excluded` and `window_forced` in `lean/RowlandMod15/Window.lean`; computed: `window/check_window.py`; task T-0030; reviewed blind by Gemini, T-0031, `reviews/T-0031.md`]. For every integer m ≥ 7, prime or not, no five consecutive states are ≡ (0, 4, 6, 0, 4) (mod m), and c_k ≡ 0, c_(k+1) ≡ 4 (mod m) force c_(k+2) ≡ 6 (mod m). The proof of Proposition 7b only uses lpf(c) ≤ m when m | c, so it carries over unchanged. For every odd m in [7, 200] prime to 15 the window lies in P₄(m) (from M = 3m) but not in the projection from 15m [computed]. For m = 11 and 13 it is the only window lost at k = 4: |P₄(11)| = 83,936 from 33 and 83,935 from 165 (also from 1,155), |P₄(13)| = 217,136 from 39 and 217,135 from 195 [computed]. Every window of length 6 or 7 mod 7 lost between moduli 21 and 105 (6 and 39 windows), and every window of length 6 mod 11 lost between 33 and 165 (10 windows), contains (0, 4, 6, 0, 4) [computed]; moduli 105 and 1,155 give the same sets mod 7 for k ≤ 6, and moduli 15, 105, 165, 195 and 1,155 give the same sets mod 5 for k ≤ 6 [computed]. So within these ranges this one exclusion accounts for every loss. More precisely [computed: `window/check_window_ext.py`, task T-0032; the loss counts recomputed independently by Codex, T-0033, `reviews/T-0033.md`], P_k^M(m) equals the set of windows of P_k^(3m)(m) with no factor (0, 4, 6, 0, 4) for (m, M) = (7, 105) and (7, 1,155) with k ≤ 7, (11, 165) and (11, 1,155) with k ≤ 5, (13, 195) with k ≤ 5 and (13, 1,365) with k ≤ 4; the numbers of windows lost mod 7 for k = 4 to 7 are 1, 6, 39, 244.

*Proof.* If c ≡ 0 and c' ≡ 4 (mod 7), then lpf(c) ∈ {3, 5, 7} and c' ≡ lpf(c) − 1, so lpf(c) = 5; hence 3 ∤ c, c ≡ 2 (mod 3), c' = c + 4 ≡ 0 (mod 3) and c'' = c + 6, which is ≡ 6 (mod 7) and ≡ 1 (mod 5). With q = lpf(c''), 5 ∤ q and c''' = c'' + q − 1 ≡ q ≢ 0 (mod 5). If c''' ≡ 0 and c'''' ≡ 4 (mod 7), the first sentence applied to c''' gives lpf(c''') = 5, a contradiction. ∎

**Proposition 7d (the projected bounds are attained by admissible integers)** [computed: `admissible/check_admissible.py`; task T-0034; A₂(7) and its least witnesses recomputed independently by Codex, T-0035, `reviews/T-0035.md`]. Let A_k(m) be the set of windows (c₀ mod m, …, c_k mod m) where c₀ is any admissible integer and c_{j+1} = c_j + lpf(c_j) − 1. Then T_k(m) ⊆ A_k(m) ⊆ P_k^M(m) for every M with m ∣ M [proved-informal: `edge_mem_E` assumes only admissibility, and Lemma 1 keeps it]. For each window of P_k^15(5) (k ≤ 6), P_k^105(7) (k ≤ 5) and W_k(15) (k ≤ 4) the checker builds an admissible integer by the Chinese remainder theorem and verifies its window directly, so A_k(m) equals these sets [computed]; the sizes are 18, 63, 221, 775, 2,718, 9,530 (m = 5), 39, 214, 1,175, 6,447, 35,377 (m = 7) and 38, 157, 640, 2,635 (m = 15). The same holds for A_k(11) = P_k^165(11) and A_k(13) = P_k^195(13) with k ≤ 3 (sizes 104, 968, 9,014 and 149, 1,689, 19,151) [computed: `admissible/check_t0036.py`; task T-0036; recomputed independently by Codex, T-0037, `reviews/T-0037.md`], whose witnesses also use least prime factors 7 and 11, and for A_4(11) = P_4^165(11) with 83,935 windows [computed, outside CI]. With `edge_proj` it follows that no odd multiple of 105 sharpens P_k(7) beyond modulus 105 for k ≤ 5, and no odd multiple of 15 sharpens P_k(5) (k ≤ 6) or W_k(15) (k ≤ 4) [proved-informal]; likewise no odd multiple of 165 (of 195) sharpens P_k(11) (P_k(13)) for k ≤ 3. So in these ranges no argument that uses only the admissibility of the first state of a window (the kind of argument behind Theorem 7 and Propositions 7b and 7c) can exclude any further window, and closing the open rows needs information about the orbit itself; the three triples of P₂(7) missing from the 5,000-state prefix are realised by the admissible integers 18,923, 47,429 and 61,619 [computed].

**Proposition 7e (a window for every prime p ≡ 2 mod 3)** [proved-lean: `family_two` and `family_step` (for every admissible integer) and `family_excluded`, `family_forced` (on the orbit) in `lean/RowlandMod15/Family.lean`, task T-0039, which does not assume p prime; proved-informal: task T-0036; reviewed blind by Gemini, T-0040, `reviews/T-0040.md`]. Let p ≥ 5 be a prime with p ≡ 2 (mod 3) and let m ≥ p + 2. If c is admissible, c ≡ 0 and c' ≡ p − 1 (mod m), then c'' ≡ p + 1 (mod m), and the next two states are not ≡ (0, p − 1) (mod m). So no admissible integer has the window (0, p − 1, p + 1, 0, p − 1) mod m. For p = 5 this is Proposition 7c.

*Proof.* Since m ∣ c, lpf(c) ≤ m, and lpf(c) ≡ c' − c + 1 ≡ p (mod m) with p < m gives lpf(c) = p. Then 3 ∤ c, so c ≡ 2 (mod 3) and c' = c + p − 1 ≡ 0 (mod 3) because p ≡ 2 (mod 3); hence lpf(c') = 3 and c'' = c + p + 1. Let q = lpf(c''), so c''' = c + p + q. If c''' ≡ 0 and c'''' ≡ p − 1 (mod m), the first sentence applied to the admissible integer c''' gives lpf(c''') = p, so p divides c''' − c − p = q and q = p; then c''' ≡ 0 gives m ∣ 2p, so m = 2p and c is even, a contradiction. ∎

**Proposition 7f (two more families)** [proved-informal: claims 24 and 27 of `admissible/NOTE.md`, task T-0058; proved-lean: `family_a_excluded` and `family_g_excluded` in `lean/RowlandMod15/FamilyG.lean`, task T-0060, under weaker hypotheses (claim 28); blind review pending (T-0061)]. Let m be odd, p a prime with 5 ≤ p < m, and a a residue mod m with gcd(a, m) > 1. (i) If p ≡ 2 (mod 3), no admissible integer has the window (a, a + p − 1, a + p + 1, a, a + p − 1) mod m; for a = 0 this is Proposition 7e. (ii) If p ≡ 1 (mod 3) and 3 ∣ m, no admissible integer has the window (a, a + p − 1, a − 2, a, a + p − 1) mod m.

*Proof.* Let l ≤ m be the least prime factor of gcd(a, m). If c ≡ a then lpf(c) ≤ l, and lpf(c) ≡ p (mod m) with both at most m forces lpf(c) = p; so 3 ∤ c and c ≡ 2 (mod 3). In (i), c' = c + p − 1 ≡ 0 (mod 3), so lpf(c') = 3, c'' = c + p + 1, and with q = lpf(c''), c''' = c + p + q. In (ii), c' ≡ 2 (mod 3), q = lpf(c') ≡ −p (mod m), and c'' ≡ a − 2 ≡ 0 (mod 3) (3 ∣ m and a ≡ c ≡ 2), so lpf(c'') = 3 and again c''' = c + p + q. In both cases c''' ≡ a and the last step give lpf(c''') = p, so p ∣ c''' − c − p = q, hence q = p and m ∣ 2p, impossible for odd m > p. ∎

In (i) the lpf sequence is p, 3, q, p as in Proposition 7e; in (ii) it is p, q, 3, p. The smallest new instances are (11, 17, 9, 11, 17) mod 33 (p = 7, case ii) and (26, 36, 38, 26, 36) mod 39 (p = 11, case i). For case (ii) with every prime factor of gcd(a, m) above p, the window lies in P₄^M(m), M = lcm(15, m), if and only if p ∤ m and gcd(a + p − 1, m) = 1 [proved-informal: the "only if" in claim 25, the "if" by an explicit walk in claim 31 of `admissible/NOTE.md`, task T-0065; computed for odd m ≤ 405, 389 windows; proved-lean for the "if": `family_g_mem`, task T-0067, claim 32, for every odd M with m ∣ M, 3 ∣ M and p ∤ M; proved-lean in both directions: `family_g_iff`, task T-0069, claim 33, for every odd M with m ∣ M, with the criterion a ≡ 2 (mod 3), p < lpf(gcd(a, m)), gcd(a + p − 1, m) = 1 and p ∤ M], and it is removed from P₄^M(m) for every odd M with m ∣ M and p ∣ M [proved-informal; computed: `admissible/check_t0058.py`, claims 25 and 26 of `admissible/NOTE.md`; proved-lean: `family_g_proj`, T-0060, for every gcd(a, m) > 1; the walk (11, 17, 9, 11, 17) of E(165) shows that p ∣ M is needed]. Likewise the window of case (i) is removed from P₄^M(m) whenever M is odd, m ∣ M and 3p ∣ M [proved-lean: `family_a_proj`, task T-0064, claim 29], and it lies in P₄^M(m), M = lcm(15, m), if and only if p ∤ M, a ≡ 2 (mod 3) when 3 ∣ m, p < lpf(gcd(a, m)) and gcd(a + p + 1, m) = 1 [proved-informal: the "only if" in claim 30, the "if" by an explicit walk in claim 31, task T-0065; computed for odd m ≤ 201: `admissible/check_t0064.py`; every explicit walk checked edge by edge for odd m ≤ 405: `admissible/check_t0065.py`; proved-lean for the "if": `family_a_mem`, task T-0067, claim 32, for every odd M with m ∣ M, 3 ∣ M and p ∤ M; proved-lean in both directions: `family_a_iff`, task T-0069, claim 33, for every odd M with m ∣ M and 3 ∣ M, where M = lcm(15, m) may be replaced by any such M]. The walks behind the "if" parts follow the lpf sequences: in case (i) the walk is r₀ → r₀ + p − 1 → r₀ + p + 1 → r₃ → r₃ + p − 1 of E(M), M = lcm(15, m), with r₀ ≡ r₃ ≡ a (mod m), both ≡ 2 (mod 3) and prime to 5 (classes mod 5 chosen so that r₀ + p + 1 and r₃ − r₀ − p are prime to 5); the middle vertex r₀ + p + 1 is a unit mod M, and the step from it adds u − 1 with u ≡ −p (mod m) a unit. Case (ii) is the same with the unit step and the step by 3 exchanged. The Lean proofs use a simpler closed cycle r₀ → r₀ + p − 1 → (r₀ + p + 1 or r₀ − 2) → r₀ → r₀ + p − 1 with r₀ ≡ a modulo the m-part of M and r₀ ≡ −1 (case i) or +1 (case ii) modulo the cofactor (claim 32).

For p = 11 and m = 13 the window (0, 10, 12, 0, 10) lies in P₄^195(13) but not in A₄(13); all other 217,134 windows of P₄^195(13) are realised by admissible integers, and the projection from 2,145 = 11 · 195 removes exactly this window [computed, outside CI: `python3 admissible/check_t0036.py --k4`]. So A₄(13) = P₄^2145(13).

Below length 4 no such window exists for small moduli: for every odd m with 5 ≤ m ≤ 35 and every k ≤ 3, A_k(m) = P_k^M(m) with M = lcm(15, m) [computed: `admissible/check_t0038.py --full`, task T-0038; in CI for k ≤ 2 and every m, and for k = 3 and m ≤ 15; m = 9 and 25 recomputed independently by Codex, T-0041, `reviews/T-0041.md`]. Each window has a directly verified admissible witness (up to 4,264 digits; output in `admissible/T-0038-full-output.txt`). With `edge_proj` it follows that no odd multiple of lcm(15, m) sharpens P_k(m) in this range [proved-informal]. The sizes are in `admissible/NOTE.md`, claim 9.

At length 4 the windows of Proposition 7e are the only obstruction for small moduli: for every odd m with 5 ≤ m ≤ 19, A₄(m) is P₄^M(m), M = lcm(15, m), minus the windows of Proposition 7e [computed: `admissible/check_t0038.py --k4 --m=N`, task T-0042; in CI for m = 5, 7, 9, 15; the sizes recomputed independently by Codex, T-0043, `reviews/T-0043.md`]. Only m = 13, 17 (one window, p = 11) and m = 19 (two windows, p = 11 and 17) lose anything; the windows with p = 5 are already outside P₄^M(m) because 5 divides M. The sizes |P₄^M(m)| run from 775 (m = 5) to 1,708,565 (m = 19); they are in `admissible/NOTE.md`, claim 12.

The windows of Proposition 7e are removed by projection exactly by the moduli their prime divides [proved-lean for the removal: `family_proj` in `lean/RowlandMod15/FamilyProj.lean`, task T-0049, p not assumed prime, statement audit pending (T-0050); computed for the converse; task T-0047, claims 17 to 19 of `admissible/NOTE.md`, checker `admissible/check_t0047.py`; claim 18 reviewed blind by Gemini, confirmed (T-0048)]. If M is an odd multiple of 3p and of m, the proof of Proposition 7e runs inside E(M), so (0, p − 1, p + 1, 0, p − 1) mod m is not in P₄^M(m). Conversely, for every odd m ≤ 151 the window lies in P₄^(M0)(m), M0 = lcm(15, m), exactly when p ∤ M0, 3 ∤ m and p < lpf(m), and then it stays in P₄^(M0 p′)(m) for every other such prime p′ [computed]. Hence for odd m in [5, 19], P₄^M(m) = A₄(m) for every odd multiple M of M0 times the primes p ≡ 2 (mod 3), 5 < p < m, p ∤ m (M = 2,145, 2,805 and 53,295 for m = 13, 17, 19) [proved-informal, from the computation above and `edge_proj`]. More precisely, for every odd M with 3m | M the window lies in P₄^M(m) if and only if 3 ∤ m, p < lpf(m) and p ∤ M [proved-lean: `family_iff` in `lean/RowlandMod15/FamilyConverse.lean`, task T-0052, both directions, core Lean only; proved-informal: claim 20 of `admissible/NOTE.md`, task T-0051, an explicit walk built by the Chinese remainder theorem; computed: `admissible/check_t0051.py` builds and checks 58,684 such walks and decides 66,100 cases exactly; independent review pending (T-0053)]. So no multiple of M0 prime to p removes it, and for odd m in [5, 19] an odd multiple M of M0 gives P₄^M(m) = A₄(m) exactly when it is a multiple of the modulus above (claim 21).

At length 5 no new obstruction appears for m = 5, 7, 9, 11: A₅(m) = P₅^M(m), M = lcm(15, m), with 2,718, 35,377, 4,401 and 781,582 windows, all realised by directly verified admissible integers [computed: `admissible/check_t0038.py --k5 --m=N`, task T-0044; in CI for m = 5, 9; claims 14 and 15 of `admissible/NOTE.md`; sizes for m = 5, 7, 9 independently recomputed in T-0045, and m = 11 independently rerun in T-0046]. For m = 13, of the 2,461,885 windows of P₅^M(13) exactly 12 are not realised: (0, 10, 12, 0, 10, 12) and (a, 0, 10, 12, 0, 10) for 2 ≤ a ≤ 12, all of them containing the window (0, 10, 12, 0, 10) excluded by Proposition 7e; every other window has a directly verified admissible witness [computed: `admissible/check_t0046.cpp`, task T-0046 by Codex, reviewed by Claude; in CI; claim 16 of `admissible/NOTE.md`]. So at length 5 the only exclusions for m ≤ 13 are those of Proposition 7e. Going further for the smallest moduli, A_k(m) = P_k^M(m) also for m = 5, 9 and k ≤ 7 (up to 63,261 windows) and for m = 7 and k ≤ 6 (194,123 windows), every window again with a directly verified witness [computed: `admissible/check_t0038.py --k=N --m=N`, task T-0056; in CI for m = 5, 9 at k = 6; claim 22 of `admissible/NOTE.md`; independent recomputation pending (T-0057)]. At length 4 the comparison of T-0042 also extends to m = 21, 27, 33 and 39, with a surprise: A₄(m) = P₄^M(m), M = lcm(15, m), for m = 21 and 27 (19,280 and 166,941 windows, all realised by directly verified admissible integers), while exactly one of the 222,208 windows mod 33, (11, 17, 9, 11, 17), and exactly two of the 551,131 windows mod 39, (26, 32, 24, 26, 32) and (26, 36, 38, 26, 36), are not realised; none of them is a window of Proposition 7e as stated. Proposition 7f explains them [computed: `admissible/check_t0038.py --k4 --m=N`, task T-0058; in CI for m = 21; claim 23 of `admissible/NOTE.md`; m = 25 pending; independent recomputation pending (T-0059)].

## 6. Modulo 105

**Computation 8** [proved-lean: `observed_105_1` in `lean/RowlandMod15/ObsC.lean`; also computed(N=2,866 states) by `mod105/check_mod105.py`]. The certified prefix exhibits 688 of the 1,198 edges of E(105).

## 7. Open rows and next steps

Within the certified prefix the following rows are not yet closed [proved-lean: the observed sets and their sizes, `observed_m_k` in `lean/RowlandMod15/ObsA.lean`, `ObsB.lean`, `ObsC.lean`; also computed(N=2,866 states) in `families/check_families.py` and `mod105/check_mod105.py`]. The edges never seen are (23, 15), (32, 24), (32, 26) mod 33; 13 edges mod 39 and 16 mod 45; and 16 triples of P₂(7) (listed in `observed_39_1`, `observed_45_1`, `observed_7_2`) [proved-lean: for each of these four rows the walks of the bound not seen in the prefix are exactly the listed ones, `∀ w, (w ∈ B ∧ w not observed) ↔ w ∈ L`]. That windows lie in each bound set is proved-lean (`window_mem`, `row_7_2_upper`). All six bound sizes are proved-lean: 214, 305 and 306 (`E33_size`, `E39_size`, `E45_size`), 1,198 (`E105_size`), 214 for (7, 2) (`P2_7_size`, `row_7_2`) and 640 for (15, 3) (`row_15_3`, `row_15_3_upper`).

| m | k | bound | observed |
|---|---|---|---|
| 33 | 1 | 214 (W) | 211 |
| 39 | 1 | 305 (W) | 292 |
| 45 | 1 | 306 (W) | 290 |
| 7 | 2 | 214 (P) | 198 |
| 15 | 3 | 640 (W) | 465 |
| 105 | 1 | 1,198 (W) | 688 |

W is the bound of Section 2 and P the projected bound of Section 5.

**Computation 9** [computed(N=5,000 states) by `families/check_extended.py` on the extended certificate `certificate_ext.json` (task T-0002, 4,999 steps, 7,618 Lucas certificates); Codex computation, reviewed by Claude in PR #22 and recomputed independently by Gemini (T-0019, `reviews/T-0019.md`); not yet proved-lean]. On the 5,000-state prefix the rows below are observed as follows.

| m | k | bound | observed at 5,000 states | first full state |
|---|---|---|---|---|
| 17 | 1 | 262 (W) | 262 | 4,459 |
| 33 | 1 | 214 (W) | 214 | 3,975 |
| 39 | 1 | 305 (W) | 304 | — |
| 45 | 1 | 306 (W) | 303 | — |
| 7 | 2 | 214 (P) | 211 | — |
| 15 | 3 | 640 (W) | 523 | — |
| 105 | 1 | 1,198 (W) | 863 | — |

So the rows (17, 1) and (33, 1) close, with least states 4,459 and 3,975 [computed(N=5,000 states)], and the four remaining open rows with k ≤ 2 each miss at most three windows.

By Theorem 2, for k = 1 the bound W₁(m) = E(m) is attained by admissible integers, so each open k = 1 row closes as soon as the orbit realises the missing edges; whether it ever does is not known [conjecture: every k = 1 row above closes]. A longer certified prefix is the direct route; Computation 9 is the first step. The literature check T-0004 (`lit/T-0004.md`) found no prior statement of such residue patterns.

## 8. Related work and novelty

The recurrence is Rowland's [1] in the shortcut form of Chamizo, Raboso and Ruiz-Cabello [2]; the orbit from 5 is OEIS A190894 [3]. A literature check on 2 December 2026 (`lit/T-0004.md`: the papers [1], [2], [4], [5], OEIS A106108, A137613, A190894, A190895 and related arXiv preprints) found no source stating these window counts or coverage indices. Related residue facts are known: Rowland shows that a(n) is eventually congruent to n mod 6 apart from stated exceptions [1, Section 5], and Chamizo, Raboso and Ruiz-Cabello characterise chains of least prime factors by conditions on partial sums modulo primes [2, Prop. 3.3]. All arguments here are elementary; no novelty is claimed.

1. E. S. Rowland, A natural prime-generating recurrence (2008), arXiv:0710.3217.
2. F. Chamizo, D. Raboso, S. Ruiz-Cabello, On Rowland's sequence, Electron. J. Combin. 18(2) (2011), P10.
3. OEIS Foundation, A190894.
4. V. Shevelev, Generalizations of the Rowland theorem, arXiv:0911.3491.
5. B. Cloitre, 10 conjectures in additive number theory, arXiv:1101.4274.

## 9. Reproduce

Python 3.8 or newer, standard library only, assertions on. The Lean proofs need only the Lean toolchain pinned in `lean/lean-toolchain`. Each command below is a CI step in `.github/workflows/verify.yml`.

| Result | Command | Expected output |
|---|---|---|
| Theorem 5 | `python3 verify.py` | `states=2866 edges=38 triples=157 previous=156 last=(14,2,5)` |
| Theorem 4, Computation 8, Section 7 row (105, 1) | `python3 mod105/check_mod105.py` | `edges=1198 sieve_first_full=508247 orbit_states=2866 orbit_edges=688` |
| Theorems 6, 7; Section 7 rows (33, 1), (39, 1), (45, 1), (7, 2), (15, 3) | `python3 families/check_families.py` | `window theorems verified: 14; open rows checked: 5` |
| Computation 9 | `python3 families/check_extended.py` | the table `m,k,working_modulus,observed,bound,first_full_state` with the rows of Computation 9 |
| Proposition 7b (sizes from M = 21 and 105) | `python3 lift/check_deep.py` | last line `T-0028: P_4(7) from modulus 105 is P_4(7) from 21 minus (0, 4, 6, 0, 4)` |
| Proposition 7c (computed part) | `python3 window/check_window.py` (about 8 s) | last line `T-0030: all assertions passed` |
| Proposition 7c (exact description of the losses) | `python3 window/check_window_ext.py` (about 35 s) | last line `T-0032: all assertions passed` |
| Proposition 7d | `python3 admissible/check_admissible.py` (about 1.5 min) | last line `T-0034: all assertions passed` |
| Proposition 7d, m = 11 and 13; sanity check of Proposition 7e | `python3 admissible/check_t0036.py` (about 15 s) | last line `T-0036: all assertions passed` |
| Section 5, A_k(m) = P_k^M(m) for odd m from 5 to 35, k ≤ 3 | `python3 admissible/check_t0038.py --full` (about an hour in all; `--m=N` runs one modulus; CI runs the default mode, about 60 s) | last line `T-0038: all assertions passed` |
| Section 5, A₄(m) for odd m from 5 to 19 (only Proposition 7e windows excluded) | `python3 admissible/check_t0038.py --k4 --m=N` for N = 5, 7, ..., 19 (about 50 minutes in all; CI runs m = 5, 7, 9, 15) | last line `T-0038: all assertions passed` |
| Section 5, lengths 6 and 7 for m = 5, 7, 9 (T-0056) | `python3 admissible/check_t0038.py --k=6 --m=5 --m=9` (about 90 s, CI); `--k=7 --m=5 --m=9` (about 9 minutes); `--k=6 --m=7` (about 18 minutes) | last line `T-0038: all assertions passed` |
| Section 5, A₄(m) for m = 21, 27, 33, 39 (T-0058) | `python3 admissible/check_t0038.py --k4 --m=N` (m = 21 about 25 s, CI; m = 27, 33 about 11 minutes; m = 39 about 22 minutes) | last line `T-0038: all assertions passed` |
| Proposition 7f, membership and removal (T-0058) | `python3 admissible/check_t0058.py` (about 6 s, CI, m ≤ 99); `--mmax=405` (about 1 minute) | last line `T-0058: all assertions passed` |
| Proposition 7f (i), membership and removal (T-0064) | `python3 admissible/check_t0064.py` (about 2 s, CI, m ≤ 99); `--mmax=201` (about 12 s) | last line `T-0064: all assertions passed` |
| Proposition 7f, explicit walks for the "if" halves (T-0065) | `python3 admissible/check_t0065.py` (about 15 s, CI) | last line `odd m <= 99: exact membership equals the criterion for every window: h 4380 (146 inside), g 18 (18 inside)` |
| Proposition 7f, the one-vertex cycles of the Lean proofs (T-0067) | `python3 admissible/check_t0067.py` (about 1 s, CI) | `odd m <= 405: 2715 windows h, 354 windows g, 15345 cycles checked edge by edge`, then `T-0067: all assertions passed` |
| Proposition 7f, both membership criteria at five moduli M per window (T-0069) | `python3 admissible/check_t0069.py` (about 5 s, CI) | `odd m <= 151: 65827 (window h, M) pairs, 1928 inside; 40670 (window g, M) pairs, 164 inside; exact membership equals the criteria of family_a_iff and family_g_iff` |
| Section 5, projections that remove the windows of Proposition 7e (T-0047) | `python3 admissible/check_t0047.py --mmax=151` (about 2 minutes; CI runs m ≤ 45) | last line `T-0047: all assertions passed` |
| Section 5, exactly which projections keep the windows of Proposition 7e (T-0051) | `python3 admissible/check_t0051.py --full` (about 2 minutes; CI runs m ≤ 61) | last line `T-0051: all assertions passed` |
| Computation 3 | `python3 onestep/check_onestep.py` | `onestep exact for odd m <= 105: moduli=52 max_bound=16543607` |
| Lemma 1; inclusion half of Theorem 2; Theorems 5, 6 and 7 in full (bounds and least states); upper bound in Proposition 7a; P_k(m) ⊆ W_k(m) for every m ≥ 2; Propositions 7b, 7c and 7e; removal of the Proposition 7e windows by projection (T-0047, claim 18) and exactly which projections keep them (T-0051, claim 20); Proposition 7f and its removal by projection (T-0060, claims 24, 26, 27); its membership criteria in both directions (T-0067, T-0069, claims 32 and 33); Computation 8 and the observed counts of Section 7 | `bash lean/checks/run.sh` (Lean 4.24.0, core only) | `lean: lemma1, theorem7, theorem5_upper, edge_mem_E, window_mem, theorem7_upper, row_7_2_upper, E105_size, P2_7_size, row_15_3, theorem5 (both bounds and minimality), all 13 rows of theorem6 and theorem7 closed with least states, observed sets of the six open rows proved; T-0021 edge_proj and Praw_sub_walks for every m >= 2; T-0028 prop7b (window (0,4,6,0,4) mod 7 excluded); T-0030 window_excluded and window_forced for every modulus m >= 7; T-0039 family_excluded and family_forced (Proposition 7e, every p >= 5 with p % 3 = 2 and m >= p + 2); T-0049 family_proj (the window of Proposition 7e is not in P_4^M(m) when M is odd, m | M and 3p | M); T-0052 family_iff (for M odd with 3m | M the window is in P_4^M(m) iff 3 does not divide m, p < lpf m and p does not divide M); T-0060 family_a_excluded, family_g_excluded, family_g_proj and family_a_proj (Proposition 7f, claims 26 and 29); T-0067 family_a_mem and family_g_mem (sufficiency halves of claims 25 and 30, every odd M with m | M, 3 | M and p not dividing M); T-0069 family_a_iff and family_g_iff (claims 25 and 30 in both directions for every odd M with m | M and 3 | M); T-0018 gaps closed (P2_5_eq_T25, W2_5_diff_T25, not_mem_W2_5_043, Praw_sub_walks_5, Praw_sub_walks_7, strengthened missing_sound); no sorry; negative controls rejected` |

## 10. Review status

Every result above was produced by one AI model and checked by another; the reviews are in `reviews/`. Theorems 2 to 7, Propositions 7a to 7e and Computations 3, 8 and 9 have been independently reviewed or recomputed, and the Lean statements behind them were audited against this text (T-0017, T-0020, T-0026). Propositions 7b, 7c and 7e were reviewed blind by Gemini (T-0029, T-0031, T-0040), which found one wrong remark in `window/NOTE.md`, now corrected, and no error in any result. The removal of the Proposition 7e windows by projection (T-0047, claim 18) was reviewed blind by Gemini (T-0048), who confirmed it and the computed list for m ≤ 45. The length-5 computations (T-0044) were independently recomputed by Codex (T-0045, T-0046, the latter reviewed by Claude). The projection results of tasks T-0049, T-0051 and T-0052 and the length-6, length-7 and m = 21 to 39 length-4 computations (T-0056, T-0058) are machine-checked (Lean kernel or CI) but their independent review is still pending (T-0050, T-0053, T-0054, T-0057, T-0059); they are marked as such where they appear. Proposition 7f (T-0058), its projection forms (claims 26 and 29) and both membership criteria (claims 32 and 33) are proved-lean (T-0060, T-0064, T-0067, T-0069); the blind review (T-0061) and the statement audits (T-0063, T-0068, T-0070) are pending. Progress is tracked in `STATUS.md`.

## 11. AI declaration

This note was written with AI models working through the task queue in `tasks/`, under the direction of Alex Zamir, who chose the project and approved every merge of another model's work. OpenAI Codex produced the mod 15 theorem and its certificate (`Rowland-Mod15.pdf`), first computed the mod 105 count, extended the certified prefix to 5,000 states (T-0002), and independently recomputed the one-step bounds and the results of tasks T-0032 to T-0042 (`reviews/T-0007-codex.md`, `reviews/T-0033.md` to `reviews/T-0043.md`). Claude (Anthropic) chose and computed the window-coverage table, the mod 3m sharpening, the exactness result and Propositions 7b to 7e, wrote the Lean proofs and wrote this note. Gemini (Google) gave a blind proof of Theorem 2 (`reviews/blind-onestep.md`), reviewed the draft (`reviews/paper-draft.md`), recomputed the 5,000-state results (`reviews/T-0019.md`), audited the Lean statements (`reviews/T-0017.md`, `reviews/T-0020.md`, `reviews/T-0026.md`) and reviewed Propositions 7b, 7c and 7e blind (`reviews/T-0029.md`, `reviews/T-0031.md`, `reviews/T-0040.md`). Every issue raised in a review has been addressed.
