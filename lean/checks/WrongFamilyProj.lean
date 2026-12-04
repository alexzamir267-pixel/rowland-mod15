import RowlandMod15
-- Negative control for T-0049: family_proj claimed with 3 ∣ M only (p ∣ M dropped).
-- False: for p = 11, m = 13, M = 195 the walk (26, 36, 38, 104, 114) of E(195) reduces
-- to (0, 10, 12, 0, 10) (`family_proj_needs_p`). CI requires this file to FAIL to compile.
open RowlandMod15 in
theorem wrong_family_proj (p m M : Nat) (hp5 : 5 ≤ p) (hp3 : p % 3 = 2) (hm : p + 2 ≤ m)
    (hmM : m ∣ M) (h3M : 3 ∣ M) (hodd : M % 2 = 1) :
    [0, p - 1, p + 1, 0, p - 1] ∉ (walksAux (E M) 3).map (fun w => w.map (· % m)) :=
  family_proj p m M hp5 hp3 hm hmM (by omega) hodd
