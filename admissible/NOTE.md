# Projected bounds are attained by admissible integers

Task T-0034 · Claude · 3 December 2026 · Status: submitted for review (T-0035)

Notation as in `paper/residue-windows.md`. An integer c is *admissible* if c >= 5, c is odd and c mod 3 != 1 (Lemma 1). For m >= 3 and k >= 1 let

A_k(m) = { (c_0 mod m, ..., c_k mod m) : c_0 admissible, c_(j+1) = c_j + lpf(c_j) - 1 }.

## Why this set

Every orbit state is admissible, so T_k(m) ⊆ A_k(m). Every admissible c steps along an edge of E(M) for every M >= 1 (`edge_mem_E`, proved-lean, which assumes only admissibility) and the next value is admissible again (Lemma 1), so A_k(m) ⊆ P_k^M(m) whenever m | M [proved-informal from these two facts]. Hence A_k(m) is the best bound that can be derived from the admissibility of the first state of a window alone: any window excluded from T_k(m) but lying in A_k(m) can only be excluded by an argument that uses the history of the orbit (or by the orbit never reaching it), not by congruences on one state. For k = 1, Theorem 2 says A_1(m) = E(m).

## Claims

1. **[computed]** A_k(5) = P_k^15(5) for k <= 6 (18, 63, 221, 775, 2,718, 9,530 windows).
2. **[computed]** A_k(7) = P_k^105(7) for k <= 5 (39, 214, 1,175, 6,447, 35,377 windows). In particular the window (0, 4, 6, 0, 4) of Proposition 7b is the only window of P_4^21(7) not realised by an admissible integer.
3. **[computed]** A_k(15) = W_k(15) for k <= 4 (38, 157, 640, 2,635 windows); W_k(15) equals P_k^105(15) here.
4. **[proved-informal, from 1 to 3 and `edge_proj`]** For every odd multiple M of 105, P_k^M(7) = P_k^105(7) for k <= 5; for every odd multiple M of 15, P_k^M(5) = P_k^15(5) for k <= 6 and P_k^M(15) = W_k(15) for k <= 4. Indeed A_k(m) ⊆ P_k^M(m) ⊆ P_k^(M0)(m) when M0 | M and M/M0 is odd (`edge_proj`, T-0021), and the two ends agree. This settles, in these ranges, the question left open in T-0032 for moduli M with more prime factors: no such M removes anything further.
5. **[computed]** The three triples of P_2(7) not seen in the 5,000-state prefix (Computation 9) are realised by admissible integers; the least are 18,923 for (2, 2, 2), 47,429 for (4, 4, 5) and 61,619 for (5, 5, 5). So the open row (7, 2) cannot be closed by any further single-state congruence argument. The same holds for the open row (15, 3): by claim 3, all 640 windows of W_3(15) are realised [a direct scan, not in CI, finds them all among admissible c <= 1,086,017].

## Method

`admissible/check_admissible.py` (standard library):

1. Builds E(M) from the definition and P_k^M(m) layer by layer (map from a projected tuple to the set of possible current vertices mod M), asserting the sizes above; they agree with `lift/check_deep.py` and `window/check_window.py` (computed independently).
2. Runs a symbolic search over lpf sequences: each step uses either an explicit small prime q (q <= max(k + 1, 5) or q | m) or a "generic" prime larger than all of them in a unit class mod L, L the least common multiple of m and the small primes. For each small prime it tracks the set of allowed residues of the current value (divisible by q exactly when q is the chosen lpf, not divisible when the lpf is larger). This search only proposes candidates.
3. For each window it turns the proposal into a concrete integer: generic classes are replaced by actual primes, every prime q up to the largest chosen prime contributes the congruence conditions "c_j ≡ 0 (mod q) if lpf(c_j) = q, c_j ≢ 0 (mod q) if lpf(c_j) > q", and the Chinese remainder theorem gives c.
4. It then recomputes the window of c from scratch, finding each least prime factor by trial division, and asserts that the verified windows are exactly P_k^M(m). Only steps 1 and 4 matter for the claims.

Negative controls: `--wrong` adds (0, 4, 6, 0, 4) to the verified set A_4(7) and fails the inclusion in P_4^105(7); a built-in self test checks that a non-admissible start is rejected.

Runtime: about 1.5 minutes (most of it in trial division of witnesses with up to 1,167 digits).

## Reproduce

```sh
python3 admissible/check_admissible.py           # last line: T-0034: all assertions passed
python3 admissible/check_admissible.py --wrong   # must fail
```

## Extension to m = 11 and 13 (T-0036)

6. **[computed]** A_k(11) = P_k^165(11) for k <= 3 (104, 968, 9,014 windows) and A_k(13) = P_k^195(13) for k <= 3 (149, 1,689, 19,151 windows). Hence, by the argument of claim 4, P_k^M(11) = P_k^165(11) for every odd multiple M of 165 and P_k^M(13) = P_k^195(13) for every odd multiple M of 195, k <= 3 [proved-informal, from these equalities and `edge_proj`].
7. **[computed, outside CI]** A_4(11) = P_4^165(11) (83,935 windows; largest witness 783 digits; 105 s). A_4(13) = P_4^195(13) minus the single window (0, 10, 12, 0, 10) (217,134 windows; largest witness 738 digits; about 3 min), and the projection from 2,145 = 11 · 195 is exactly this set, so A_4(13) = P_4^2145(13).
8. **[proved-informal]** The missing window is an instance of a family (paper, Proposition 7e): for every prime p >= 5 with p ≡ 2 (mod 3) and every m >= p + 2, no admissible integer has the window (0, p - 1, p + 1, 0, p - 1) mod m. Proof: m | c gives lpf(c) <= m, and lpf(c) ≡ p (mod m) forces lpf(c) = p; then c ≡ 2 (mod 3), so 3 | c + p - 1 and c'' = c + p + 1; if c''' = c + p + q (q = lpf(c'')) is ≡ 0 and c'''' ≡ p - 1, the same argument gives lpf(c''') = p, so p | q, q = p and m | 2p, impossible for odd m >= p + 2. For p = 5 this is Proposition 7c (T-0030). The generator of claim 7 only proposes witnesses, so the absence of a witness proves nothing by itself; this argument is what shows the window is not in A_4(13).

Method (`admissible/check_t0036.py`, standard library). The generator of claims 1 to 5 cannot propose a step with lpf 7 for m = 11 or lpf 7, 11 for m = 13. The new generator uses only concrete primes p <= 2,000 as least prime factors, tracks the allowed residues mod every prime q <= m as bit masks, keeps at most 64 states with distinct masks per window, and treats the last step goal-directed (for each window not yet realised, only primes in the right class mod m are tried). Each proposal becomes an integer by the Chinese remainder theorem over all primes up to the largest one used, and its window is recomputed from scratch by trial division (`window_of` of `check_admissible.py`). The checker asserts that the directly verified windows equal P_k^(15m)(m). Negative control: `--wrong` adds (0, 0, 0) mod 11, which is not in P_2^165(11) (a step 0 -> 0 mod 11 needs lpf = 1 mod 11 at a multiple of 11), and the checker fails. A first version that forbade repeating a prime within one window missed exactly (0, 2, 0, 2) and (0, 6, 0, 6) mod 11, which need lpf 3 twice; both are realised once repeats are allowed. A sanity check of claim 8 scans admissible c < 100,000 for (p, m) = (5, 7), (11, 13), (11, 15), (11, 21), (17, 19), (17, 25): 586 starts with c ≡ 0 and c' ≡ p - 1 (mod m), each followed by c'' ≡ p + 1 and none completing the window [computed]. Runtime about 15 s.

```sh
python3 admissible/check_t0036.py           # last line: T-0036: all assertions passed
python3 admissible/check_t0036.py --wrong   # must fail
python3 admissible/check_t0036.py --k4      # claim 7, a few minutes
```

## Open

- The conjecture A_k(m) = P_k^M(m) with M = lcm(15, m) is false: A_4(13) misses (0, 10, 12, 0, 10) of P_4^195(13) (claims 7 and 8). Is A_k(m) = P_k^M(m) when M is the product of m, 15 and every prime p < m with p ≡ 2 (mod 3)? [conjecture; true in the ranges of claims 1 to 7, and for k <= 3 and odd m <= 35 by claim 10]. Which windows of P_4^(M0)(m) are not in A_4(m) besides those of Proposition 7e? None for odd m <= 19 (claim 12, T-0042); length 5 is task T-0044.

## Every odd modulus from 5 to 35, k <= 3 (T-0038)

Let M0 = lcm(15, m).

9. **[computed]** For every odd m with 5 <= m <= 35 and every k <= 3, A_k(m) = P_k^(M0)(m). The sizes |P_1|, |P_2|, |P_3| are:

| m | M0 | k = 1 | k = 2 | k = 3 |
|---|---|---|---|---|
| 5 | 15 | 18 | 63 | 221 |
| 7 | 105 | 39 | 214 | 1,175 |
| 9 | 45 | 21 | 81 | 306 |
| 11 | 165 | 104 | 968 | 9,014 |
| 13 | 195 | 149 | 1,689 | 19,151 |
| 15 | 15 | 38 | 157 | 640 |
| 17 | 255 | 262 | 3,997 | 60,987 |
| 19 | 285 | 331 | 5,720 | 98,859 |
| 21 | 105 | 81 | 505 | 3,116 |
| 23 | 345 | 492 | 10,446 | 221,804 |
| 25 | 75 | 410 | 6,755 | 110,725 |
| 27 | 135 | 171 | 1,701 | 16,848 |
| 29 | 435 | 793 | 21,556 | 585,977 |
| 31 | 465 | 910 | 26,575 | 776,105 |
| 33 | 165 | 214 | 2,172 | 21,963 |
| 35 | 105 | 598 | 10,316 | 176,737 |

   Every window has a directly verified admissible witness, and no window of P_k^(M0)(m) is excluded. The rows m = 5, 7, 11, 13 and 15 repeat claims 1, 2, 3 and 6 with a separate program.
10. **[proved-informal, from 9 and `edge_proj`]** For these m and k, P_k^M(m) = P_k^(M0)(m) for every odd multiple M of M0. In particular the conjecture at the end of claim 8 (M = M0 times the primes p < m with p = 2 (mod 3)) holds for k <= 3 and odd m <= 35, and it holds already with M0: below k = 4 the extra primes are not needed. The first window that needs them is the length-4 window of Proposition 7e.
11. **[proved-lean]** Proposition 7e (claim 8) for every p >= 5 with p = 2 (mod 3) and every m >= p + 2: `family_excluded` and `family_forced` in `lean/RowlandMod15/Family.lean` (T-0039). Primality of p is not assumed; the hypotheses force lpf(c) = p. The last step is shorter than in claim 8: if lpf(c''') = p then p divides c''' - c - p = q = lpf(c''), so p divides c'' = c + p + 1 and hence p divides 1.

Method (`admissible/check_t0038.py`, standard library, written without importing the other checkers). It rebuilds E(M0) and P_k^(M0)(m) from the definition. For each window it runs a depth-first search over concrete least-prime-factor sequences: a step of class d (mod m) uses the prime p = d if d is a prime <= m, or a prime p > m with p = d (mod m), taken from the first T primes of that class for T = 8, 40, 200, 1,000 in turn. A prefix is pruned when its conditions clash at 2, 3, a prime of m or a chosen prime (no other prime can clash because each forbids at most k <= 4 residues). The integer c comes from the Chinese remainder theorem over every prime up to the largest one used, and each claimed least prime factor is checked directly: p_j is prime (sieve), p_j divides c_j, and gcd(c_j, product of the primes below p_j) = 1. A window without a witness goes to an exact exclusion test: any realising c fixes, for every step, either a prime <= m in the right class or a prime > m in a unit class, and then for every prime q <= m the residues of c and of the large primes mod q must satisfy "q divides c_j iff p_j = q, and q does not divide c_j when p_j > q"; the test runs these conditions as a small automaton mod q for every pattern. If no pattern passes every q <= m, no admissible integer has the window. The test excludes (0, 4, 6, 0, 4) mod 7 and mod 19 and (0, 10, 12, 0, 10) mod 13 in the self test, and on a sample of every 50th realised window it never excludes one. A window that is neither realised nor excluded makes the script fail; none occurs.

An earlier version took only 12 primes per class and failed on (0, 12, 0, 12) mod 17: it needs lpf 13, then a prime p = 6 (mod 17), p = 2 (mod 13), p = 1 (mod 3), then lpf 13 again; the least such p is past the first 12 primes of the class. With the staged lists it is realised.

Negative control: `--wrong` adds (0, 0, 0) mod 7, which is not in P_2^105(7), and the checker fails. Runtime: about 25 s in CI mode (about 60 s after the T-0042 change to the witness search) (k <= 2 for every m, k = 3 for m <= 15); `--full` (k = 3 for every m) took about 20 minutes per large modulus (m = 29, 31) on one core; witnesses have up to 4,264 digits. The output of `--full`, run separately for each m, is in `admissible/T-0038-full-output.txt` (2,201,174 windows realised for k = 1, 2, 3 together).

```sh
python3 admissible/check_t0038.py           # last line: T-0038: all assertions passed
python3 admissible/check_t0038.py --full    # claim 9 in full
python3 admissible/check_t0038.py --wrong   # must fail
```

## Length 4 for every odd modulus from 5 to 19 (T-0042)

Let M0 = lcm(15, m) and let F(m) be the set of windows (0, p - 1, p + 1, 0, p - 1) mod m with p >= 5, p = 2 (mod 3) and m >= p + 2 (Proposition 7e).

12. **[computed]** For every odd m with 5 <= m <= 19, A_4(m) = P_4^(M0)(m) minus F(m). In detail:

| m | M0 | \|P_4^(M0)(m)\| | windows of F(m) in P_4^(M0)(m) | realised |
|---|---|---|---|---|
| 5 | 15 | 775 | none | 775 |
| 7 | 105 | 6,447 | none | 6,447 |
| 9 | 45 | 1,161 | none | 1,161 |
| 11 | 165 | 83,935 | none | 83,935 |
| 13 | 195 | 217,135 | (0, 10, 12, 0, 10) | 217,134 |
| 15 | 15 | 2,635 | none | 2,635 |
| 17 | 255 | 930,546 | (0, 10, 12, 0, 10) | 930,545 |
| 19 | 285 | 1,708,565 | (0, 10, 12, 0, 10), (0, 16, 18, 0, 16) | 1,708,563 |

   Every window outside F(m) has a directly verified admissible witness (up to 1,862 digits), and every window of F(m) in P_4^(M0)(m) is excluded both by the exact test of the checker and by Proposition 7e [proved-lean, `family_excluded`]. So for these m every window of P_4^(M0)(m) that no admissible integer realises is a window of Proposition 7e; no other obstruction occurs at length 4. The windows of F(m) with p = 5 are already outside P_4^(M0)(m) because 5 divides M0 (Proposition 7c); the ones that remain are those with p = 11 or 17, which do not divide M0. The rows m = 11 and 13 repeat claim 7 with a separate program.
13. **[proved-informal, from 12 and `edge_proj`]** For these m, every odd multiple M of M0 gives P_4^M(m) between A_4(m) and P_4^(M0)(m), so the most any larger projection can remove is F(m) (at most two windows). Whether the projection from M0 times the primes p < m with p = 2 (mod 3) removes all of F(m) was checked only for m = 13 (claim 7). Answered in claims 17 to 19 (T-0047): yes, for every odd multiple of M1.

Method: `admissible/check_t0038.py --k4 --m=N`, the T-0038 checker with one change. Before the depth-first witness search, it now drops the least-prime-factor patterns that fail the exact test at some prime q <= m; such patterns cannot give a witness. Without this, the shared search budget ran out on dead patterns: for m = 11 and k = 4 five windows were left unresolved, for example (6, 10, 3, 7, 0), whose steps all have class 5 mod 11 and need four primes = 16 (mod 33); it is realised with least prime factors 181, 313, 379, 577. The exclusion side and the direct verification of each witness are unchanged, so the claims of T-0038 are unaffected; the CI mode was rerun with the same counts. The checker asserts the k = 4 sizes and that the excluded set equals F(m) intersected with P_4^(M0)(m) for each m in the table. Runtime on one core: under 15 s for m = 5, 7, 9, 15 (in CI, with the negative control `--wrong`); about 1, 3, 13 and 32 minutes for m = 11, 13, 17, 19. Output: `admissible/T-0042-k4-output.txt`.

```sh
python3 admissible/check_t0038.py --k4 --m=5 --m=7 --m=9 --m=15   # CI, last line: T-0038: all assertions passed
python3 admissible/check_t0038.py --k4 --m=19                     # one row of claim 12, about 32 minutes
python3 admissible/check_t0038.py --k4 --m=7 --wrong              # must fail
```

## Length 5 for m = 5, 7, 9 (T-0044, partial)

Call a window of length 5 explained if its first or its last length-4 sub-window lies in F(m) (Proposition 7e); an explained window is not realised.

14. **[computed]** For m = 5, 7 and 9, A_5(m) = P_5^(M0)(m): every window has a directly verified admissible witness and none is excluded.

| m | M0 | \|P_5^(M0)(m)\| | explained | realised | largest witness |
|---|---|---|---|---|---|
| 5 | 15 | 2,718 | 0 | 2,718 | 73 digits |
| 7 | 105 | 35,377 | 0 | 35,377 | 161 digits |
| 9 | 45 | 4,401 | 0 | 4,401 | 207 digits |
| 11 | 165 | 781,582 | 0 | 781,582 | 866 digits (claim 15) |

   F(m) has no window in P_4^(M0)(m) for these m (claim 12), so no length-5 window is explained, and none is excluded: at length 5 no new obstruction appears for m <= 9. Separate check for m = 5 [computed]: the admissible c <= 10^6 realise 2,249 distinct length-5 windows mod 5, all in P_5^15(5) (Claude, scratch script, own sieve). The value 35,377 = |P_5^105(7)| agrees with the independent Codex recomputation for T-0033 (PR #37, |B_5|).
15. **[computed]** m = 11: A_5(11) = P_5^165(11), all 781,582 windows realised by directly verified admissible integers (largest witness 866 digits), none excluded or explained; one core, 2,007 s (about 33 minutes). The size agrees with the counting method of `reviews/T-0043.md` (PR #41). m = 13: |P_5^195(13)| = 2,461,885 by the same counting method [computed]; the Python checker run (about 2.4 GB for the projected sets) did not finish within the session; the modulus 13 is settled in claim 16 (T-0046), which also reruns m = 11 independently.

16. **[computed(N=3,243,467 projected windows)]** For length five and M0 = lcm(15, m), the independent compiled checker finds the following.

   | m | M0 | Projected | Realised | Excluded | Explained by Proposition 7e | Unresolved |
   |---|---|---|---|---|---|---|
   | 11 | 165 | 781,582 | 781,582 | 0 | 0 | 0 |
   | 13 | 195 | 2,461,885 | 2,461,873 | 12 | 12 | 0 |

   The excluded windows modulo 13 are the tuple (0, 10, 12, 0, 10, 12) and the eleven tuples (a, 0, 10, 12, 0, 10) for 2 <= a <= 12. None is outside Proposition 7e. The original Python checker reached k = 4 on this base. The complete length-five runs used `check_t0046.cpp`. It enumerates projected walks by tracking all reachable lifted endpoints for each projected prefix, applies the claim 9 exact small-prime exclusion test with bit masks, and constructs a CRT witness for each surviving tuple. The checker verifies every selected least prime factor by divisibility and coprimality with its smaller-prime primorial. It then checks the full window directly. The negative control perturbs the CRT seed and fails the direct residue assertion. The complete output is in `T-0046-k5-output.txt`. Its largest witness for m = 11 has 741 digits, against 866 digits in claim 15: the two checkers search for witnesses differently, and both sets of witnesses are checked directly.

   Author Codex (T-0046); reviewed by Claude in PR #61 (own recomputation of the 12 excluded windows from the definition of E(195), rerun of the checker with identical output). The checker is the first in this repository that needs a library outside the standard library: GMP with its C++ interface (`libgmp-dev` on Debian or Ubuntu; the CI step installs it).

   ```sh
   c++ -O3 -std=c++17 -Wall -Wextra -Werror admissible/check_t0046.cpp -lgmpxx -lgmp -o check_t0046
   ./check_t0046 11          # about 5 s, last line: T-0046: all assertions passed
   ./check_t0046 13          # about 13 s, last line: T-0046: all assertions passed
   ./check_t0046 11 --wrong  # must fail
   ```


Method: `admissible/check_t0038.py --k5 --m=N`, the T-0042 checker with two changes. (a) The feasibility pruning in the witness search no longer assumes at most four steps: it also tests every prime q <= k, because a prime q forbids at most k residues and can only clash when q <= k (for k = 5 this adds q = 5; the CRT construction asserts that no clash is missed, and every witness is still checked directly). (b) At k = 5 the checker computes the explained windows, asserts that they are all excluded, and prints the excluded windows that are not explained. The self test checks the explained-window rule on two windows mod 13. Runtime on one core: 7 s (m = 5), 6 s (m = 9), 106 s (m = 7). CI runs m = 5 and 9, and the negative control `--k5 --m=7 --wrong`. Output: `admissible/T-0044-k5-output.txt`.

```sh
python3 admissible/check_t0038.py --k5 --m=5 --m=9   # CI, last line: T-0038: all assertions passed
python3 admissible/check_t0038.py --k5 --m=7         # about 2 minutes
python3 admissible/check_t0038.py --k5 --m=7 --wrong # must fail
```

## Which projections remove the windows of Proposition 7e (T-0047)

For a prime p >= 5 with p = 2 (mod 3) and an odd m >= p + 2, write w_p(m) = (0, p - 1, p + 1, 0, p - 1) mod m, and call p free for m if p does not divide M0 = lcm(15, m).

17. **[computed]** For every odd m with 7 <= m <= 151 and every such p (726 pairs):
    - w_p(m) lies in P_4^(M0)(m) if and only if p is free, 3 does not divide m and p < lpf(m) (269 pairs; the condition on 3 already follows from p < lpf(m), since p >= 5, and is kept to name the mod-3 obstruction; blind review T-0048 by Gemini gives a CRT proof of the "if" direction and confirms the list for m <= 45). The other cases are immediate: for 3 | m the residue p - 1 = 1 (mod 3) is not admissible, and when m | c the least prime factor of c is at most lpf(m), so a step of p - 1 from residue 0 needs p <= lpf(m).
    - w_p(m) lies neither in P_4^(M0 p)(m) nor in P_4^(L)(m), L = lcm(3p, m).
    - If w_p(m) lies in P_4^(M0)(m), it also lies in P_4^(M0 p')(m) for every other free prime p'. So each window of Proposition 7e is removed by its own prime and by no other free prime.
    - For m = 13, 17, 19 and M1 = M0 times the free primes of the family (M1 = 2,145, 2,805, 53,295), no window of F(m) lies in P_4^(M1)(m).
18. **[proved-informal; proved-lean: `family_proj` in `lean/RowlandMod15/FamilyProj.lean`, T-0049, for every p >= 5 with p = 2 (mod 3), prime or not, every m >= p + 2 and every odd M with m | M and 3p | M]** Let p >= 5 be a prime with p = 2 (mod 3), m odd with m >= p + 2, and M an odd multiple of lcm(3p, m). Then w_p(m) is not in P_4^M(m).
    *Proof.* Step rule: let r = 0 (mod m) and let (r, s) be an edge of E(M) with s = r + p - 1 (mod m). Since m divides r and M, m divides g = gcd(r, M), so g > 1 and s = r + q - 1 (mod M) for a prime q with q <= q0 = lpf(g) <= lpf(m) <= m. Then q = p (mod m) and 3 <= q <= m, p < m give q = p. As p divides M, p is not one of the primes below q0 that do not divide M, so p = q0 and s = r + p - 1 (mod M): p divides r, and 3 does not divide g, so 3 does not divide r and r = 2 (mod 3) (residues = 1 (mod 3) have no successors since 3 | M).
    Suppose (r0, ..., r4) is a walk of E(M) that reduces to w_p(m). By the step rule p | r0 and r0 = 2 (mod 3), so r1 = r0 + p - 1 = 0 (mod 3). Then 3 divides gcd(r1, M), its least prime is 3, and r1 has the single successor r2 = r1 + 2 = r0 + p + 1, so r2 = 1 (mod p). The next step is r3 = r2 + u - 1 (mod M) where u is a unit mod M or a prime other than p (the least prime of gcd(r2, M) divides r2 = 1 (mod p), and the other allowed primes do not divide M). In both cases p does not divide u, so r3 = u (mod p) is not 0. But r3 = 0 and r4 = r3 + p - 1 (mod m), so the step rule gives p | r3, a contradiction. ∎
    Reviewed blind by Gemini (T-0048, `reviews/T-0048.md`): confirmed, same argument. This is the proof of Proposition 7e run inside E(M); it uses 3 | M for the middle step and p | M for the last one. The checker confirms it for M = M0 p and M = L in the range of claim 17.
19. **[proved-informal, from claims 12, 18 and `edge_proj`]** For every odd m with 5 <= m <= 19 and every odd multiple M of M1, P_4^M(m) = A_4(m). Indeed A_4(m) ⊆ P_4^M(m) ⊆ P_4^(M0)(m) (`edge_proj`), P_4^(M0)(m) minus A_4(m) is F(m) by claim 12, and claim 18 removes every window of F(m) because each prime of F(m) divides M. (For m <= 11 and m = 15 already M0 works, since F(m) has no window in P_4^(M0)(m).) This answers the question of claim 13: the projection from M1 removes all of F(m). Among the projections from M0 p' with one free prime p', only p' = p removes w_p(m) (claim 17); no other multiple of M0 not divisible by p removes it either (claim 20, T-0051).

Method: `admissible/check_t0047.py`, written from the definition of E(M) in the paper without the T-0038 checker. It decides membership of a single window in P_4^M(m) by following the sets of lifts mod M layer by layer, and only lists the successors in the required residue class mod m. Self test: |E(15)| = 38, |E(105)| = 1,198, |P_4^15(5)| = 775, |P_4^21(7)| = 6,448, |P_4^105(7)| = 6,447, Proposition 7b, and an orbit window. Outside CI, its projection code also gives |P_4^(M0)(m)| = 83,935, 217,135 and 930,546 for m = 11, 13, 17, as in claim 12. Runtime on one core: under a second for m <= 45 (CI), about 2 minutes for m <= 151. Negative control `--wrong` (it negates the rule of the first item of claim 17). Output: `admissible/T-0047-output.txt`.

```sh
python3 admissible/check_t0047.py              # CI, last line: T-0047: all assertions passed
python3 admissible/check_t0047.py --mmax=151   # claim 17 in full, about 2 minutes
python3 admissible/check_t0047.py --wrong      # must fail
```

## Exactly which projections keep the windows of Proposition 7e (T-0051)

Notation as in the T-0047 section. Claim 19 left open whether a multiple of M0 not divisible by p can remove w_p(m). It cannot.

20. **[proved-lean: `family_iff` in `lean/RowlandMod15/FamilyConverse.lean`, T-0052; proved-informal; computed check below]** Let p >= 5 be a prime with p = 2 (mod 3), m odd with m >= p + 2, and M odd with 3m | M. Then w_p(m) lies in P_4^M(m) if and only if 3 does not divide m, p < lpf(m) and p does not divide M.
    *Proof.* Only if. (i) If 3 | m, the second residue r1 = p - 1 = 1 (mod 3), which has no successor because 3 | M. (ii) If p > lpf(m), let (r0, r1) be the first edge. As m divides r0 and M, g = gcd(r0, M) > 1 and r1 = r0 + q - 1 (mod M) for a prime q with 3 <= q <= lpf(g) <= lpf(m) < p; reducing mod m gives q = p (mod m) with 3 <= q < p < m, impossible. (iii) If p | M (this includes p = lpf(m), since then p | m), claim 18 applies because 3p | M.
    If. Write M = product of prime powers. Choose r0 by the Chinese remainder theorem with r0 = 0 modulo the power of every prime of m, r0 = 2 modulo the power of 3, and, modulo the power of every other prime l of M (so l >= 5), a residue with r0 != 0 and r0 != -(p + 1) (mod l). Choose r3 the same way, except that for the other primes l the conditions are r3 != 0 and r3 != r0 + p (mod l). Put r1 = r0 + p - 1, r2 = r0 + p + 1 and r4 = r3 + p - 1 (mod M). Then:
    - r0 -> r1: the primes of gcd(r0, M) are those of m, so its least prime is lpf(m) > p; p is a prime with 3 <= p < lpf(m) and p does not divide M, so r0 + p - 1 is a successor.
    - r1 -> r2: r1 = 2 + p - 1 = 0 (mod 3), so the least prime of gcd(r1, M) is 3 and the only successor is r1 + 2 = r2.
    - r2 -> r3: r2 = 2 (mod 3); for a prime l of m, r2 = p + 1 (mod l) is nonzero because l >= lpf(m) >= p + 2; for the other primes r2 = r0 + p + 1 != 0 by the choice of r0. So gcd(r2, M) = 1 and every r2 + u - 1 with u a unit is a successor. Take u = r3 - r2 + 1: u = 1 (mod 3), u = -p != 0 (mod l) for the primes of m, and u != 0 modulo the other primes by the choice of r3. So u is a unit.
    - r3 -> r4: as for r0 -> r1.
    The walk reduces mod m to (0, p - 1, p + 1, 0, p - 1). ∎
    Lean (T-0052): `family_iff` proves the equivalence exactly as stated (p prime in the sense of `isPrimeB`). The "if" direction `family_conv` uses the special case r3 = r0 of the construction, with r0 = 0 modulo the m-part A of M and r0 = -1 modulo the cofactor B (so r0 = 2 mod 3, and r2 = r0 + p + 1 = p modulo every prime of B, a unit because p does not divide M); the splitting M = A B (`split`) and the Chinese remainder step (`crt_zero_neg_one`, from `bezout`) are proved in core Lean. The "only if" direction is `conv_three`, `conv_lpf` and `family_proj`. Negative control `lean/checks/WrongFamilyConv.lean` (p not dividing M dropped) must fail.
    In particular, among the odd multiples M of M0 = lcm(15, m), the window w_p(m) is removed exactly by those divisible by p (when it lies in P_4^(M0)(m) at all). The case M = M0 is the first item of claim 17.
21. **[proved-informal, from claims 12, 18, 20 (proved-lean) and `edge_proj`]** For odd m with 5 <= m <= 19 and an odd multiple M of M0, P_4^M(m) = A_4(m) if and only if 11 | M for m = 13 and 17, and 11 · 17 | M for m = 19; for the other m it always holds. Indeed A_4(m) ⊆ P_4^M(m) ⊆ P_4^(M0)(m), the difference P_4^(M0)(m) minus A_4(m) is the set of windows of F(m) listed in claim 12, and by claim 20 such a window w_p(m) lies in P_4^M(m) exactly when p does not divide M. So the odd multiples of M0 that work are exactly the multiples of M1 of claim 19 (2,145 = 195 · 11, 2,805 = 255 · 11 and 53,295 = 285 · 11 · 17 for m = 13, 17, 19), and M1 is the least of them.

Method: `admissible/check_t0051.py`, standard library, written from the definition of E(M) without importing the other checkers. (A) When the right-hand side of claim 20 holds, it builds r0, ..., r4 by the construction above (CRT over the prime powers of M) and checks each edge with a direct test of the definition and the reduction mod m. (B) For M up to a bound it decides membership of w_p(m) in P_4^M(m) exactly (sets of lifts layer by layer) and asserts that the answer equals the right-hand side, so both directions are tested, including M with square factors (9, 25, 49, p^2 and so on) and m with 3 | m or p > lpf(m). Self test: |E(15)| = 38, |E(105)| = 1,198, Proposition 7b, and the walk `walk195` of `FamilyProj.lean`. Negative control `--wrong` (it predicts membership also when p | M) fails at once on (p, m, M) = (5, 7, 105).
[computed] CI (6 s): 4,723 walks built and checked for every odd m <= 61, every p of the family and M = lcm(3, m) e with odd e <= 151; 7,683 exact decisions with M <= 12,000 (3,117 in). `--full` (2 minutes): 58,684 walks for m <= 151 and e <= 401; 66,100 exact decisions with M <= 30,000 (18,680 in); all agree. Output: `admissible/T-0051-full-output.txt`.

```sh
python3 admissible/check_t0051.py           # CI, last line: T-0051: all assertions passed
python3 admissible/check_t0051.py --full    # about 2 minutes
python3 admissible/check_t0051.py --wrong   # must fail
```

## Lengths 6 and 7 for m = 5, 7, 9 (T-0056)

22. **[computed]** For m = 5 and 9 and every k <= 7, and for m = 7 and every k <= 6, A_k(m) = P_k^(M0)(m), M0 = lcm(15, m): every window has a directly verified admissible witness and none is excluded. So up to these lengths no obstruction beyond the projected bound appears for these moduli, and by `edge_proj` no odd multiple of M0 sharpens P_k(m) there [proved-informal, from the computation].

| m | M0 | k = 6 | largest witness | k = 7 | largest witness |
|---|---|---|---|---|---|
| 5 | 15 | 9,530 | 85 digits | 33,414 | 99 digits |
| 7 | 105 | 194,123 | 223 digits | not run | |
| 9 | 45 | 16,686 | 366 digits | 63,261 | 507 digits |

   The sizes agree with a second projection code, `projections` in `window/check_window.py` (which also gives 194,123 for m = 7 in `window/check_window_ext.py`) [computed]. Sanity check [computed, Claude, scratch script with its own sieve]: the admissible c <= 10^6 realise 12,902 distinct windows of length 7 mod 5, 27,165 of length 6 mod 7 and 20,325 of length 7 mod 9, all inside the bound sets. For m = 7 the length-4 window (0, 4, 6, 0, 4) of Proposition 7c is already outside P_4^105(7), so no window of P_6^105(7) contains it; that every remaining window is realised is the content of the claim. **[open]** m = 7 at k = 7 (1,065,205 windows), m = 11 at k = 6.

Method: `admissible/check_t0038.py --k=N --m=N`, the T-0044 checker unchanged except for the option `--k=N` and the asserted sizes; the witness search and the exact exclusion test already handle any length (the feasibility pruning tests every prime q <= k). Runtimes on one core: m = 5 and 9 to k = 7 together 9 minutes; m = 7 to k = 6 18 minutes (this run used the option before the size table EXPECTED_K67 was added; its size 194,123 is also asserted by `window/check_window_ext.py`). Output: `admissible/T-0056-output.txt`.

```sh
python3 admissible/check_t0038.py --k=6 --m=5 --m=9          # CI (about 90 s), last line: T-0038: all assertions passed
python3 admissible/check_t0038.py --k=7 --m=5 --m=9          # about 9 minutes
python3 admissible/check_t0038.py --k=6 --m=7                # about 18 minutes
python3 admissible/check_t0038.py --k=6 --m=5 --wrong        # must fail (perturbed expected size)
```

## Length 4 for m = 21, 27, 33, 39 and two more families of excluded windows (T-0058)

23. **[computed]** For m = 21 and 27 and every k <= 4, A_k(m) = P_k^(M0)(m), M0 = lcm(15, m): every window has a directly verified admissible witness and none is excluded. For m = 33, A_k(33) = P_k^165(33) for k <= 3, and A_4(33) = P_4^165(33) minus the single window (11, 17, 9, 11, 17), which the exact test excludes and which is **not** a window of Proposition 7e. No window of Proposition 7e lies in P_4^(M0)(m) for these m, as claim 20 predicts (3 | m for 21, 27, 33). For m = 39, A_k(39) = P_k^195(39) for k <= 3, and A_4(39) = P_4^195(39) minus exactly two windows, (26, 32, 24, 26, 32) (claim 24) and (26, 36, 38, 26, 36) (claim 27); again neither is a window of Proposition 7e as stated (that needs c = 0 (mod m)). **[running]** m = 25 (1,816,775 windows) was still running at the time of this note; it moves to T-0062 if it does not finish.

| m | M0 | k = 4 | excluded | largest witness (k <= 4) | runtime (one core) |
|---|---|---|---|---|---|
| 21 | 105 | 19,280 | none | 253 digits | 23 s |
| 25 | 75 | 1,816,775 | pending | | more than 75 min |
| 27 | 135 | 166,941 | none | 420 digits | 3.7 min |
| 33 | 165 | 222,208 | (11, 17, 9, 11, 17) | 507 digits | 6.9 min |
| 39 | 195 | 551,131 | (26, 32, 24, 26, 32), (26, 36, 38, 26, 36) | 674 digits | 22 min |
   The k = 4 sizes agree with the second projection code `projections` in `window/check_window.py`, which gives [81, 505, 3,116, 19,280], [410, 6,755, 110,725, 1,816,775], [171, 1,701, 16,848, 166,941], [214, 2,172, 21,963, 222,208] and [305, 3,722, 45,284, 551,131] (m = 39) for k = 1 to 4 [computed]; the k <= 3 sizes for m <= 33 repeat claim 9. Sanity check [computed, Claude, scratch script with its own sieve and trial division]: the admissible c <= 10^6 realise 8,352 distinct windows of length 4 mod 21, 25,670 mod 27 and 27,413 mod 33, all inside the bound sets.

24. **[proved-informal; proved-lean: `family_g_excluded` in `lean/RowlandMod15/FamilyG.lean`, T-0060, under weaker hypotheses: p >= 5 (not assumed prime, no condition mod 3), m >= p + 2 with 3 | m (not assumed odd), gcd(a, m) > 1 (no condition on its prime factors; a = 2 (mod 3) follows)]** (Second family.) Let m be odd with 3 | m, p >= 7 a prime with p = 1 (mod 3), and a a residue mod m with a = 2 (mod 3), gcd(a, m) > 1 and every prime factor of gcd(a, m) larger than p. Then no admissible integer has the window

    g_{p,a}(m) = (a, a + p - 1, a - 2, a, a + p - 1) (mod m).

   Proof. Let l be the least prime factor of gcd(a, m); p < l < m (l = m would make m prime, but 3 | m and l > 7). Write c, c', c'', c''', c'''' for five consecutive states. If c = a (mod m) then l | c and 3 does not divide c, so lpf(c) <= l, and c' - c = lpf(c) - 1 = p - 1 (mod m) gives lpf(c) = p (mod m); both are below m, so lpf(c) = p. Then c' = c + p - 1 = 2 (mod 3), and q = lpf(c') satisfies q - 1 = c'' - c' = -p - 1 (mod m), so q = -p (mod m). Next c'' = a - 2 = 0 (mod 3), so lpf(c'') = 3 and c''' = c'' + 2 = c + p + q. Now c''' = a (mod m) and c'''' - c''' = p - 1 (mod m), so the same argument gives lpf(c''') = p. Hence p divides c''' - c = p + q, so p | q and q = p; then 2p = 0 (mod m), so m | p (m odd), impossible since 3 | m and p >= 7 is prime. The smallest instance is m = 33, p = 7, a = 11, the window of claim 23; for m = 39 it is (26, 32, 24, 26, 32). The structure mirrors Proposition 7e: there the lpf sequence is p, 3, q, p with p = 2 (mod 3); here it is p, q, 3, p with p = 1 (mod 3) (for p = 2 (mod 3), c' = 0 (mod 3) and the second step would be 3).

25. **[proved-lean in both directions: `family_g_iff` in `lean/RowlandMod15/FamilyIff.lean`, T-0069, for every odd M with m | M (claim 33); proved-informal: necessity below, sufficiency in claim 31 (T-0065); sufficiency proved-lean for every odd M with m | M, 3 | M, p ∤ M (claim 32, T-0067); computed for odd m <= 405, 389 windows]** A window g_{p,a}(m) of claim 24 lies in P_4^(M0)(m) if and only if p does not divide m and gcd(a + p - 1, m) = 1. Necessity: in E(M0) a vertex r = a (mod m) is not a unit (l divides it), so its steps are q0 = lpf(gcd(r, M0)) <= l and the odd primes below q0 not dividing M0; a step of class p (mod m) must then be p itself (both below m), which is not allowed when p | M0, since p does not divide r (p does not divide a because l > p). If a prime r' divides gcd(a + p - 1, m), then r' is neither 3 (a + p - 1 = 2 (mod 3)) nor m (m is not prime), every step from a vertex = a + p - 1 (mod m) uses a prime <= r' < m, and the class -p (mod m) would need the prime m - p, which is even. In the range checked, every window of the family lies in P_4^(M0)(m) for m <= 99 (18 windows, m = 33, 39, 51, 57, 69, 87, 93, 99); the first exceptions are m = 165, 195 (5 divides gcd(a + p - 1, m)) and 231 (7 | m).

26. **[proved-informal; computed for the same range; proved-lean: `family_g_proj` in `lean/RowlandMod15/FamilyG.lean`, T-0060, for p >= 5, m >= p + 2 with 3 | m, gcd(a, m) > 1, and every odd M with m | M and p | M; `walk165` shows the walk (11, 17, 9, 11, 17) of E(165), so p | M cannot be dropped]** If M is odd, m | M, M/m is odd and p | M, then g_{p,a}(m) is not in P_4^M(m). In a walk r_0 -> ... -> r_4 of E(M) with this window, r_0 is not a unit (l divides it) and its steps are primes <= q0 <= l < m, so the first step is the prime p, which requires q0 = p, that is p | r_0; likewise p | r_3. The third step is 3 (3 | r_2, so q0 = 3). The second step adds s - 1 where s is a unit mod M or a prime other than p, so p does not divide s. Then r_3 = r_0 + p + s (mod M) and p | M give p | s, a contradiction. Computed check: every window of the family in P_4^(M0)(m) (354 for odd m <= 405) is removed by the projection from M0 p and kept by the projections M0 r for the first three to six other primes r < m not dividing M0. So, as for Proposition 7e (claims 18 and 20), the prime p must divide the working modulus to see this exclusion.

27. **[proved-informal; proved-lean: `family_a_excluded` and `family_a_forced` in `lean/RowlandMod15/FamilyG.lean`, T-0060, for p >= 5 with p = 2 (mod 3), not assumed prime, m >= p + 2 (not assumed odd) and gcd(a, m) > 1; `family_excluded` is the case a = 0]** (Proposition 7e at a residue other than 0.) Let m be odd, p a prime with 5 <= p < m and p = 2 (mod 3), and a a residue mod m with gcd(a, m) > 1. Then no admissible integer has the window (a, a + p - 1, a + p + 1, a, a + p - 1) (mod m). For a = 0 this is Proposition 7e. Proof. Let l be the least prime factor of gcd(a, m), so l <= m. If c = a (mod m) then lpf(c) <= l, and lpf(c) = p (mod m) with p < m and lpf(c) <= m forces lpf(c) = p (lpf(c) = m would need m prime and m = p (mod m)). So 3 does not divide c, hence c = 2 (mod 3) (the orbit never meets 1 (mod 3)), c' = c + p - 1 = 0 (mod 3), lpf(c') = 3 and c'' = c + p + 1. With q = lpf(c''), c''' = c + p + q = a (mod m), and the last step gives lpf(c''') = p as before; so p | q, q = p, and m | 2p, impossible for odd m > p. The instance of claim 23 is m = 39, p = 11, a = 26. In claim 24 the hypothesis "every prime factor of gcd(a, m) larger than p" can be dropped in the same way: when it fails, the window is not realised for the trivial reason that lpf(c) <= l < p, or p | m. The checker `check_t0038.py` now asserts, for every k = 4 run, that every excluded window lies in Proposition 7e, claim 24 or claim 27, and that every window of these families in P_4^(M0)(m) is excluded. Whether a window of claim 27 lies in P_4^M(m), and which M remove it: claims 29 and 30.

28. **[proved-lean, T-0060]** The Lean proofs of claims 24, 26 and 27 need less than the statements above. In claim 24 the last step is shorter: with q = lpf(c'), the states are c, c + p - 1, c + p + q - 2, c + p + q; if lpf(c + p + q) = p then p | q, and q | c' = c + p - 1 with p | c gives p | p - 1, impossible. This uses neither p = 1 (mod 3) nor primality of p nor m odd; for p = 2 (mod 3) the window is still excluded (then c' = 0 (mod 3), and the same argument applies). The hypothesis gcd(a, m) > 1 alone forces lpf(c) = p, since gcd(a, m) divides c and so lpf(c) <= m. In claim 26 the hypothesis "M/m odd" is implied by M odd, and p need not be prime.

29. **[proved-lean: `family_a_proj` in `lean/RowlandMod15/FamilyG.lean`, T-0064]** (Projection form of claim 27.) Let p >= 5 with p = 2 (mod 3) (not assumed prime), m >= p + 2, a a residue with gcd(a, m) > 1, and M odd with m | M and 3p | M. Then h_{p,a}(m) = (a, a + p - 1, a + p + 1, a, a + p - 1) is not in P_4^M(m). The proof is that of claim 18 at the residue a: the first and last steps are steps by p (so p | r_0 and p | r_3), the second is the step by 3, and the third adds u - 1 with p ∤ u, while r_3 = r_0 + p + u (mod p). For a = 0 this is `family_proj`. The hypothesis p | M cannot be dropped: (26, 36, 38, 26, 36) is itself a walk of E(195) (`walk195_a`), so h_{11,26}(39) lies in P_4^195(39).

30. **[proved-lean in both directions: `family_a_iff` in `lean/RowlandMod15/FamilyIff.lean`, T-0069, for every odd M with m | M and 3 | M (claim 33); proved-informal: necessity below, sufficiency in claim 31 (T-0065); sufficiency proved-lean for every odd M with m | M, 3 | M, p ∤ M (claim 32, T-0067); computed for odd m <= 201, 30,261 windows, 632 of them in P_4^(M0)(m)]** For p prime, 5 <= p <= m - 2, p = 2 (mod 3), and gcd(a, m) > 1, the window h_{p,a}(m) lies in P_4^(M0)(m), M0 = lcm(15, m), if and only if p ∤ M0, a = 2 (mod 3) when 3 | m, p < lpf(gcd(a, m)), and gcd(a + p + 1, m) = 1. Each window in P_4^(M0)(m) is removed by the projection from M0 p (claim 29) and kept by the projections M0 r for the first three odd primes r != p not dividing M0 [computed, same range]. Necessity. If p | M0, claim 29. If 3 | m and a != 2 (mod 3), a vertex r_0 = a (mod m) is not 1 (mod 3) (no such vertex in E(M0)), so 3 | r_0 and every step from r_0 is by 3, of class 3 != p (mod m). If p > lpf(gcd(a, m)) (p = lpf(gcd(a, m)) would give p | M0), every step from r_0 uses a prime q <= lpf(gcd(r_0, M0)) <= lpf(gcd(a, m)) < p < m, so q != p (mod m). If a prime l divides gcd(a + p + 1, m), then l < m (l = m would make m prime, a = 0, and gcd(p + 1, m) = 1), every step from r_2 = a + p + 1 (mod m) uses a prime q <= l < m, and the class -p - 1 (mod m) needs q = m - p, which is even. For a = 0 the criterion is that of claim 20 at M = M0 (gcd(p + 1, m) = 1 holds automatically when p < lpf(m)). In the range checked the windows inside are those with 3 ∤ m, or 3 | m and a = 2 (mod 3), for example h_{11,26}(39), h_{11,17}(51), h_{11,38}(57) and h_{17,38}(57); the first ones cut by the last condition alone are h_{11,13}(65) (5 | 25), h_{11,68}(85) and h_{11,65}(91). Checker: `admissible/check_t0064.py` (standard library; CI for m <= 99 with negative control `--wrong`; output for m <= 201 in `admissible/T-0064-output.txt`); it also tests its membership routine on the walks `walk195`, `walk165` and `walk195_a` of the Lean files.

31. **[proved-informal, T-0065; the conclusion proved-lean by a simpler walk in claim 32 (T-0067); computed: every walk built and checked edge by edge for odd m <= 405 (2,715 windows h, 354 windows g), and the criteria of claims 25 and 30 equal exact membership for odd m <= 99 (4,380 windows h, 18 windows g)]** (Sufficiency in claims 25 and 30.) Let m be odd and M0 = lcm(15, m), so the primes of M0 are 3, 5 and those of m. Call a residue r mod M0 *p-ready* for a residue a mod m and a prime p >= 7 if r = a (mod m), r = 2 (mod 3), 5 ∤ r, and every prime factor of gcd(a, m) exceeds p. Then gcd(r, M0) > 1 and its least prime is the least prime of gcd(a, m) (the primes of M0 dividing r are the primes of m dividing a, since 3 ∤ r and 5 ∤ r), which exceeds p; so if also p ∤ M0, the step by p (r -> r + p - 1) is an edge of E(M0). (p = 5 never occurs: 5 | M0.)
   (i) Claim 30. Assume p ∤ M0, a = 2 (mod 3) when 3 | m, p < lpf(gcd(a, m)) and gcd(a + p + 1, m) = 1. Choose r_0 and r_3 = a (mod m), both = 2 (mod 3) (consistent with r = a (mod m) when 3 | m), and, when 5 ∤ m, r_0 = x and r_3 = y (mod 5) with x ∉ {0, -(p + 1)} and y ∉ {0, x + p} (possible, four classes minus one each; when 5 | m, 5 ∤ a because lpf(gcd(a, m)) > p >= 7, and nothing is chosen). Put r_1 = r_0 + p - 1, r_2 = r_1 + 2, r_4 = r_3 + p - 1. Then r_0 -> r_1 is a step by p (r_0 is p-ready). r_1 = 2 + 2 - 1 = 0 (mod 3) since p = 2 (mod 3), so gcd(r_1, M0) has least prime 3 and r_1 -> r_1 + 2 = r_2 is its only edge. r_2 = r_0 + p + 1 is a unit mod M0: it is 2 (mod 3), prime to m by gcd(a + p + 1, m) = 1, and nonzero mod 5 by the choice of x (or, when 5 | m, by the gcd condition). So r_2 -> r_3 is an edge as soon as u = r_3 - r_2 + 1 is a unit mod M0: u = a - (a + p + 1) + 1 = -p (mod m), prime to m because p ∤ m; u = 2 - 2 + 1 = 1 (mod 3); u = y - x - p != 0 (mod 5) by the choice of y (when 5 | m, u = -p != 0). Finally r_3 is p-ready, so r_3 -> r_4 is a step by p. The reduction mod m is (a, a + p - 1, a + p + 1, a, a + p - 1), and every r_i avoids the class 1 (mod 3) (2, 0, 2, 2, 0). So h_{p,a}(m) ∈ P_4^(M0)(m).
   (ii) Claim 25. Here 3 | m, p >= 7 is a prime with p = 1 (mod 3), a = 2 (mod 3), every prime factor of gcd(a, m) exceeds p, p ∤ m (equivalently p ∤ M0) and gcd(a + p - 1, m) = 1. Choose r_0 = a (mod m) (so r_0 = 2 (mod 3)) and r_2 = a - 2 (mod m) (so r_2 = 0 (mod 3)), and, when 5 ∤ m, r_0 = x, r_2 = y (mod 5) with x ∉ {0, 1 - p} and y ∉ {x + p - 2, -2} (four and five classes minus at most one and two); put r_1 = r_0 + p - 1, r_3 = r_2 + 2, r_4 = r_3 + p - 1. Then r_0 -> r_1 is a step by p (r_0 is p-ready). r_1 is a unit mod M0: r_1 = 2 + 1 - 1 = 2 (mod 3), prime to m by gcd(a + p - 1, m) = 1, and x + p - 1 != 0 (mod 5) (when 5 | m, by the gcd condition). u = r_2 - r_1 + 1 is a unit: -p (mod m), 0 - 2 + 1 = 2 (mod 3), y - x - p + 2 != 0 (mod 5) (when 5 | m, -p != 0). So r_1 -> r_2 is an edge. Since 3 | r_2, r_2 -> r_2 + 2 = r_3 is an edge, r_3 = a (mod m), r_3 = 2 (mod 3) and r_3 = y + 2 != 0 (mod 5) (when 5 | m, r_3 = a (mod 5)), so r_3 is p-ready and r_3 -> r_4 is a step by p. The reduction is g_{p,a}(m), so g_{p,a}(m) ∈ P_4^(M0)(m).
   Together with the necessity arguments of claims 25 and 30, both criteria are proved-informal for every odd m. The hypothesis p <= m - 2 of claim 30 is not used here. Checker: `admissible/check_t0065.py` (standard library; builds both walks by the Chinese remainder theorem exactly as above and tests each edge against the definition of E(M0), which it first checks against |E(15)| = 38, |E(105)| = 1,198 and the edges of `walk165`; CI with negative control `--wrong`, which drops the condition gcd(a + p + 1, m) = 1 and fails at h_{11,13}(65)). Its first lines of output give the counts above; 632 agrees with claim 30 and 389 (all windows of claim 25) splits as 354 inside and 35 outside.

32. **[proved-lean: `family_a_mem`, `family_g_mem` (and `family_a_mem_lcm`, `family_g_mem_lcm` at M = lcm(15, m)) in `lean/RowlandMod15/FamilyMem.lean`, T-0067; computed: every cycle below built and checked edge by edge for odd m <= 405 at five moduli M per window (2,715 windows h, 354 windows g, 15,345 cycles)]** (Sufficiency in claims 25 and 30 for every admissible projection modulus.) The windows of claims 25 and 30 lie in P_4^M(m) not only for M = M0 but for every odd M with m | M, 3 | M and p ∤ M, under the same conditions on p and a (for h: p prime, p >= 5, p = 2 (mod 3), gcd(a, m) >= 2, p < lpf(gcd(a, m)), gcd(a + p + 1, m) = 1, a = 2 (mod 3) when 3 | m; for g: p prime, p = 1 (mod 3), 3 | m, a = 2 (mod 3), gcd(a, m) >= 2, p < lpf(gcd(a, m)), gcd(a + p - 1, m) = 1). Neither 5 | M, nor that the primes of M are those of 15 m, nor m >= p + 2 is used. The walk is simpler than in claim 31: a closed cycle through one vertex. Split M = A B with A the m-part of M and B prime to m, and choose r0 = a (mod A) and r0 = -1 (mod B) for h, r0 = +1 (mod B) for g. For h the cycle is r0 -> r0 + p - 1 -> r0 + p + 1 -> r0 -> r0 + p - 1 (steps by p, by 3, by the unit M - p, by p); for g it is r0 -> r0 + p - 1 -> r0 - 2 -> r0 -> r0 + p - 1 (steps by p, by the unit M - p, by 3, by p). A prime of M dividing r0 lies in A (a prime of B would divide 1), so it divides m and a and exceeds p; a prime of B dividing the unit vertex (r0 + p + 1 for h, r0 + p - 1 for g) would divide p. r0 = 2 (mod 3) in both cases (from a when 3 | m; from -1 when 3 | B). Checker: `admissible/check_t0067.py` (standard library; CI with negative control `--wrong`, which drops gcd(a + p + 1, m) = 1 and fails at h_{11,13}(65), M = 195); Lean negative control `lean/checks/WrongFamilyMem.lean`. The necessity halves of claims 25 and 30 are proved-lean in claim 33 (T-0069).

33. **[proved-lean: `family_a_iff`, `family_g_iff` (and `family_a_iff_lcm`, `family_g_iff_lcm` at M = lcm(15, m)) in `lean/RowlandMod15/FamilyIff.lean`, T-0069; computed: exact membership equals both criteria for every odd m <= 151 at five moduli M per window (65,827 pairs (h, M), 1,928 inside; 40,670 pairs (g, M), 164 inside)]** (Claims 25 and 30 for every admissible projection modulus.) Let M be odd with m | M and 3 | M, p prime with p >= 5 and m >= p + 2, and gcd(a, m) >= 2. If p = 2 (mod 3), then h_{p,a}(m) lies in P_4^M(m) if and only if a = 2 (mod 3) when 3 | m, p < lpf(gcd(a, m)), gcd(a + p + 1, m) = 1 and p ∤ M. If p = 1 (mod 3) and 3 | m, then g_{p,a}(m) lies in P_4^M(m) if and only if a = 2 (mod 3), p < lpf(gcd(a, m)), gcd(a + p - 1, m) = 1 and p ∤ M. The "if" directions are claim 32; the parts p ∤ M are claims 26 and 29. The rest of the necessity rests on one observation (`step_small`): from a vertex r = x (mod m) with gcd(x, m) >= 2, every edge of E(M) is a step by an odd q <= lpf(gcd(r, M)) <= lpf(gcd(x, m)) <= m (q = lpf(gcd(r, M)) divides the odd M, or q is an odd prime below it), and r is not 1 (mod 3) when 3 | M. (a) If lpf(gcd(a, m)) < p, the first step would need q = p (mod m) with 2 <= q < p < m (`first_small`); lpf(gcd(a, m)) = p would give p | M. (b) If 3 | m, then a = 1 (mod 3) leaves r_0 without successor, and a = 0 (mod 3) gives lpf(gcd(a, m)) = 3 < p (`first_three`). (c) If gcd(a + p + 1, m) >= 2 (window h, step r_2 -> r_3) or gcd(a + p - 1, m) >= 2 (window g, step r_1 -> r_2), the step goes from x to x - p - 1 (mod m), so m | p + q with 2 <= q <= m, hence q = m - p, which is even since m and p are odd (`step_neg_p`). Unlike the informal argument of claims 25 and 30, this uses neither that the primes of M are those of 15 m nor 5 | M. Instances in the Lean file: h_{11,13}(65) is not in P_4^195(65) (5 | gcd(25, 65)) and g_{7,104}(195) is not in P_4^195(195) (5 | gcd(110, 195)) although 7 ∤ 195, 104 = 2 (mod 3) and lpf(gcd(104, 195)) = 13 > 7. Checker: `admissible/check_t0069.py` (standard library; builds E(M) from the definition, which it first checks against |E(15)| = 38, |E(105)| = 1,198 and the walks `walk165`, `walk195`, `walk195_a`; decides membership of every window of both families exactly for M = L, 3 L, 5 L, p L and q L, L = lcm(3, m), q the least prime >= 7 not dividing L other than p, and asserts that it equals the criterion; CI for m <= 151 in about 5 s, with negative control `--wrong`, which drops gcd(a + p + 1, m) = 1 and fails at h_{11,13}(65), M = 195); Lean negative control `lean/checks/WrongFamilyIff.lean`.

**[open]** The prime moduli 23, 29, 31 and m = 35 at k = 4 (millions of windows; for m = 23, claim 20 predicts exactly two excluded windows, w_11(23) and w_17(23)). Whether Proposition 7e and claims 24 and 27 account for every exclusion at length 4 for every odd m.

Method: claim 23 uses `admissible/check_t0038.py --k4 --m=N`, extended by the second family (`family_g_windows`: every exclusion must lie in one of the two families, and the claim-24 windows in P_4^(M0)(m) must be excluded) and by the new rows of EXPECTED_K4. Claims 25 and 26 use `admissible/check_t0058.py` (standard library, does not import the other checkers): it builds E(M) from the definition, tests membership of each window of the family layer by layer, checks the criterion of claim 25, the removal by M0 p and the non-removal by other primes, and finds none of these windows among the admissible c <= 200,000 for m = 33, 39, 51. Output: `admissible/T-0058-output.txt`.

```sh
python3 admissible/check_t0038.py --k4 --m=21                # CI (about 25 s), last line: T-0038: all assertions passed
python3 admissible/check_t0038.py --k4 --m=21 --wrong        # must fail (perturbed expected size)
python3 admissible/check_t0038.py --k4 --m=27 --m=33         # about 11 minutes
python3 admissible/check_t0038.py --k4 --m=39                # about 22 minutes
python3 admissible/check_t0038.py --k4 --m=25                # more than 75 minutes (pending, T-0062)
python3 admissible/check_t0058.py                            # CI (about 6 s), m <= 99, last line: T-0058: all assertions passed
python3 admissible/check_t0058.py --mmax=405                 # about 1 minute
python3 admissible/check_t0058.py --wrong                    # must fail (a realised window added to the family)
python3 admissible/check_t0065.py                            # CI (about 15 s), claim 31
python3 admissible/check_t0065.py --wrong                    # must fail (gcd(a + p + 1, m) = 1 dropped)
python3 admissible/check_t0067.py                            # CI (about 1 s), claim 32
python3 admissible/check_t0067.py --wrong                    # must fail (gcd(a + p + 1, m) = 1 dropped)
```
