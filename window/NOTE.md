# The window (0, 4, 6, 0, 4) for every modulus m ≥ 7

Task T-0030 · Claude · 3 December 2026 · Status: submitted for review (T-0031)

Notation as in `paper/residue-windows.md` and `lift/NOTE.md`: c_1 = 5, c_(k+1) = c_k + lpf(c_k) - 1; E(M) is the candidate edge set of Section 2; for m | M with M/m odd, P_k^M(m) is the set of reductions mod m of the k-edge walks of E(M), and T_k(m) ⊆ P_k^M(m) by `edge_proj` (T-0021).

## Claims

1. **[proved-lean]** (`window_excluded`, `window_forced` in `lean/RowlandMod15/Window.lean`) For every integer m ≥ 7, no five consecutive states are ≡ (0, 4, 6, 0, 4) (mod m); and c_k ≡ 0, c_(k+1) ≡ 4 (mod m) imply c_(k+2) ≡ 6 (mod m).
2. **[computed]** For every odd m in [7, 200] prime to 15, the window lies in P_4^(3m)(m) and not in P_4^(15m)(m). For odd m in [7, 200] divisible by 3 or 5 it is already outside P_4^(3m)(m).
3. **[computed]** m = 11: |P_k^33(11)| = 104, 968, 9,014, 83,936 for k = 1..4; moduli 165 and 1155 give 83,935 at k = 4 and the same sets below; the lost window is (0, 4, 6, 0, 4). m = 13: |P_k^39(13)| = 149, 1,689, 19,151, 217,136; modulus 195 gives 217,135, losing only the window.
4. **[computed]** m = 7: moduli 105 and 1155 give the same sets for k ≤ 6 (39, 214, 1,175, 6,447, 35,377, 194,123), against 21 (…, 6,448, 35,383, 194,162). Each of the 1 + 6 + 39 lost windows contains (0, 4, 6, 0, 4) as a factor. m = 11, k = 5: the 10 windows lost from 33 to 165 all contain it. m = 5: moduli 15, 105, 165, 195 and 1155 give the same sets for k ≤ 6.
5. **[computed(N=5,000 states)]** On the certified prefix the window does not occur modulo any m in [7, 300] (sanity check of claim 1).

## Proof of claim 1

The proof of Proposition 7b (`lift/NOTE.md`) works verbatim. Let c be a state with m | c and c' ≡ 4 (mod m). Since c ≥ 5 is odd and m | c, the least divisor ≥ 2 of c is at most m, so 3 ≤ lpf(c) ≤ m and c' - c = lpf(c) - 1 lies in [2, m - 1]; it is ≡ 4 (mod m), so lpf(c) = 5. Then 5 | c, 3 ∤ c, c ≡ 2 (mod 3), c' = c + 4 ≡ 0 (mod 3), c'' = c + 6 ≡ 6 (mod m) and c'' ≡ 1 (mod 5). With q = lpf(c''), 5 ∤ q, so c''' = c'' + q - 1 ≢ 0 (mod 5). If c''' ≡ 0 and c'''' ≡ 4 (mod m), the first step applied to c''' gives lpf(c''') = 5, a contradiction. ∎

Primality of m is not used. For m = 5 the Lean remainder equality c (k + 2) % m = 6 fails because 6 is not reduced mod 5 (c_1, c_2, c_3 = 5, 9, 11 has 11 % 5 = 1 ≠ 6, although 11 ≡ 6 mod 5 as a congruence); this is the negative control `lean/checks/WrongWindow.lean`. (Corrected after the review T-0031, which found that an earlier wording claimed 11 ≢ 6 mod 5.)

## Method of claims 2 to 4

`window/check_window.py` builds E(M) from the definition with its own sieve and asserts that it equals the construction of `lift/check_deep.py` for M = 15, 21, 33, 105, 165. P_k^M(m) is computed layer by layer as a map from each projected tuple to the bitmask of vertices mod M where a walk with that projection ends. Membership of a single window is tested by following only that window.

## Reproduce

```sh
python3 window/check_window.py           # about 8 s
python3 window/check_window.py --wrong   # claims the window is in P_4^165(11); must fail
bash lean/checks/run.sh                  # builds Window.lean; WrongWindow.lean must fail
```

## Exact description of the losses (T-0032)

**[computed]** `window/check_window_ext.py` asserts P_k^M(m) = { w in P_k^(3m)(m) : no factor of w equals (0, 4, 6, 0, 4) } for (m, M, k) = (7, 105 or 1155, k <= 7), (11, 165 or 1155, k <= 5), (13, 195, k <= 5) and (13, 1365, k <= 4). The windows lost mod 7 number 1, 6, 39, 244 for k = 4, 5, 6, 7; mod 11 and mod 13 they number 1 at k = 4 and 10, 12 at k = 5. One inclusion is automatic (a factor of a walk is a walk, and the window is not in P_4^M(m) when 15m | M); the computation checks the other.

## Open

Is every loss under a larger projection explained by this one window? Within the ranges above, yes. Untested: m = 7 at k ≥ 8; m = 11, 13 at k ≥ 6; moduli M with more prime factors (for example 15015 for m = 7).
