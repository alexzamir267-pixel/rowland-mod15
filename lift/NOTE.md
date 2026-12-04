# A four-step exclusion mod 7: larger moduli can sharpen the projected bound

Task T-0028 · Claude · 3 December 2026 · Status: submitted for review (T-0029)

Notation as in `paper/residue-windows.md`: c_1 = 5, c_(k+1) = c_k + lpf(c_k) - 1; E(M) is the candidate edge set of Section 2; for m | M, P_k^M(m) is the set of reductions mod m of the k-edge walks of E(M). By `edge_proj` (T-0021) every odd multiple M of m gives a valid bound T_k(m) ⊆ P_k^M(m). Section 5 of the paper uses M = 3m.

## Claims

1. **[computed]** |P_k^21(7)| = 39, 214, 1,175, 6,448 and |P_k^105(7)| = 39, 214, 1,175, 6,447 for k = 1, 2, 3, 4. The sets agree for k <= 3, and P_4^21(7) \ P_4^105(7) = {(0, 4, 6, 0, 4)}. So the conjecture recorded in T-0027 (a larger multiple never sharpens the bound) is false.
2. **[proved-lean]** (`prop7b`, `lean/RowlandMod15/Seven.lean`) No five consecutive states of the orbit are ≡ (0, 4, 6, 0, 4) (mod 7). In fact c_k ≡ 0 and c_(k+1) ≡ 4 force c_(k+2) ≡ 6 (`seven_forced`), and then c_(k+3) ≡ 0 forces c_(k+4) ≢ 4.
3. **[computed]** The window (0, 4, 6, 0, 4) is a walk of E(7) and lies in P_4^21(7), so neither one-step bound modulo 7 or 21 excludes it.
4. **[computed]** For m = 5 (k <= 5) and m = 15 (k <= 4), modulus 105 gives the same sets as modulus 15: 18, 63, 221, 775, 2,718 and 38, 157, 640, 2,635.
5. **[computed(N=5,000 states)]** On the certified 5,000-state prefix the orbit shows 1,674 of the 6,447 windows of P_4^105(7), and all its 4-step windows mod 7 lie in P_4^105(7).

Exploratory runs not in CI [computed, confirmed by the review T-0029]: M = 147 and M = 231 give 6,448 for (7, 4), the same as M = 21; at k = 5, M = 21 gives 35,383 and M = 105 gives 35,377.

## Proof of claim 2

Let c be a state (odd, c mod 3 ∈ {0, 2}) with c ≡ 0 and c' = c + lpf(c) - 1 ≡ 4 (mod 7).

*Step 1: lpf(c) = 5.* Since 7 | c and c is odd, lpf(c) ∈ {3, 5, 7}, and c' ≡ lpf(c) - 1 (mod 7). Only lpf(c) = 5 gives 4.

*Step 2: c'' ≡ 6 (mod 7) and c'' ≡ 1 (mod 5).* As lpf(c) = 5, 3 ∤ c, so c ≡ 2 (mod 3) and 5 | c. Then c' = c + 4 ≡ 0 (mod 3), so lpf(c') = 3 and c'' = c + 6, which is ≡ 6 (mod 7) and ≡ 1 (mod 5).

*Step 3.* Let q = lpf(c''). Since c'' ≡ 1 (mod 5), 5 ∤ q, and c''' = c'' + q - 1 ≡ q ≢ 0 (mod 5). If c''' ≡ 0 and c'''' ≡ 4 (mod 7), Step 1 applied to the state c''' gives lpf(c''') = 5, so 5 | c''', a contradiction. ∎

The argument uses the residues mod 3, 5 and 7 over four steps, which is why the projection from 105 = 3 · 5 · 7 sees it while the projection from 21 does not. The (5, 2) exclusion of Theorem 7 has the same shape with the moduli 3 and 5.

## Method of claim 1

`lift/check_deep.py` builds E(M) from the definition (standard library only; it does not import the repository's `window_coverage.py`) and computes P_k^M(m) layer by layer: a map from each projected tuple to the set of vertices mod M at which some walk with that projection ends. This avoids listing the walks of E(105). The script was cross-checked by hand against `families/window_coverage.py` (`candidate_edges(M)` equals its edge set for M = 15, 21, 35, 105, 231, and both give 6,448 for P_4^21(7)) during the run, but the CI step uses only its own construction.

## Reproduce

```sh
python3 lift/check_deep.py           # under 1 s
python3 lift/check_deep.py --wrong   # claims 6,448 from M = 105; must fail
```

The Lean statements are built by `lean/checks/run.sh`; `lean/checks/WrongSeven.lean` (residue 5 instead of 6 in `seven_forced`) must fail to compile.

## Open

- Does M = 1155 = 3 · 5 · 7 · 11 remove further windows mod 7? For which (m, k) does the first loss occur when m = 5, 11 or 13?
- Every k-step bound used here is still a set of walks of a finite graph; the four-step exclusion shows that information about more than two consecutive steps matters even for a prime modulus.
