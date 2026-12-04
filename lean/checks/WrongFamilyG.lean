import RowlandMod15
-- Negative control for T-0060: family_g_proj claimed without p ∣ M.
-- False: for p = 7, m = 33, a = 11, M = 165 the walk (11, 17, 9, 11, 17) of E(165)
-- reduces to g_{7,11}(33) (`family_g_proj_needs_p`). CI requires this file to FAIL to compile.
open RowlandMod15 in
theorem wrong_family_g_proj (p m M a : Nat) (hp5 : 5 ≤ p) (hm : p + 2 ≤ m) (h3m : 3 ∣ m)
    (hmM : m ∣ M) (hodd : M % 2 = 1) (hg : Nat.gcd a m ≠ 1) :
    [a % m, (a + p - 1) % m, (a + m - 2) % m, a % m, (a + p - 1) % m] ∉
      (walksAux (E M) 3).map (fun w => w.map (· % m)) :=
  family_g_proj p m M a hp5 hm h3m hmM (by omega) hodd hg

-- Second false variant: family_a_proj claimed with 3 ∣ M only (p ∣ M dropped). False for
-- p = 11, m = 39, a = 26, M = 195 (`family_a_proj_needs_p`).
open RowlandMod15 in
theorem wrong_family_a_proj (p m M a : Nat) (hp5 : 5 ≤ p) (hp3 : p % 3 = 2) (hm : p + 2 ≤ m)
    (hmM : m ∣ M) (h3M : 3 ∣ M) (hodd : M % 2 = 1) (hg : Nat.gcd a m ≠ 1) :
    [a % m, (a + p - 1) % m, (a + p + 1) % m, a % m, (a + p - 1) % m] ∉
      (walksAux (E M) 3).map (fun w => w.map (· % m)) :=
  family_a_proj p m M a hp5 hp3 hm hmM (by omega) hodd hg
