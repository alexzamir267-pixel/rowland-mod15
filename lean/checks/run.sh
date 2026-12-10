#!/usr/bin/env bash
# Lean checker (T-0008 to T-0021): build, confirm no sorry and only standard axioms,
# cross-check W2 with verify.py, and confirm that false statements are rejected.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 checks/gen_prefix.py --check
lake build
if grep -rn --include='*.lean' -E '\bsorry\b|\badmit\b|native_decide' RowlandMod15 RowlandMod15.lean; then
  echo "forbidden tactic found" >&2; exit 1
fi
diff <(lake env lean checks/Axioms.lean) checks/axioms.expected
lake env lean checks/W2.lean | python3 checks/compare_w2.py
lake env lean checks/Edges.lean | python3 checks/compare_edges.py
lake env lean checks/Sharpen.lean | python3 checks/compare_sharpen.py
lake env lean checks/Prefix.lean
lake env lean checks/Cover.lean
lake env lean checks/Obs.lean
for wrong in checks/Wrong*.lean; do
  if lake env lean "$wrong" >/dev/null 2>&1; then
    echo "negative control $wrong compiled: checker would accept a false statement" >&2; exit 1
  fi
done
echo "lean: lemma1, theorem7, theorem5_upper, edge_mem_E, window_mem, theorem7_upper, row_7_2_upper, E105_size, P2_7_size, row_15_3, theorem5 (both bounds and minimality), all 13 rows of theorem6 and theorem7 closed with least states, observed sets of the six open rows proved; T-0021 edge_proj and Praw_sub_walks for every m >= 2; T-0028 prop7b (window (0,4,6,0,4) mod 7 excluded); T-0030 window_excluded and window_forced for every modulus m >= 7; T-0039 family_excluded and family_forced (Proposition 7e, every p >= 5 with p % 3 = 2 and m >= p + 2); T-0049 family_proj (the window of Proposition 7e is not in P_4^M(m) when M is odd, m | M and 3p | M); T-0052 family_iff (for M odd with 3m | M the window is in P_4^M(m) iff 3 does not divide m, p < lpf m and p does not divide M); T-0060 family_a_excluded, family_g_excluded, family_g_proj and family_a_proj (Proposition 7f, claims 26 and 29); T-0067 family_a_mem and family_g_mem (sufficiency halves of claims 25 and 30, every odd M with m | M, 3 | M and p not dividing M); T-0069 family_a_iff and family_g_iff (claims 25 and 30 in both directions for every odd M with m | M and 3 | M); T-0018 gaps closed (P2_5_eq_T25, W2_5_diff_T25, not_mem_W2_5_043, Praw_sub_walks_5, Praw_sub_walks_7, strengthened missing_sound); no sorry; negative controls rejected"
