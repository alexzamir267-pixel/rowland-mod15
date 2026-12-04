import RowlandMod15
-- Negative control for T-0052: family_conv claimed without p ∤ M.
-- False: for p = 5, m = 7, M = 105 the window (0, 4, 6, 0, 4) is not in P_4^105(7)
-- (`family_proj`). CI requires this file to FAIL to compile.
open RowlandMod15 in
theorem wrong_family_conv (p m M : Nat) (hprime : isPrimeB p = true) (hp5 : 5 ≤ p)
    (hp3 : p % 3 = 2) (hm : p + 2 ≤ m) (hm3 : m % 3 ≠ 0) (hlpf : p < lpf m)
    (hmM : m ∣ M) (h3M : 3 ∣ M) (hodd : M % 2 = 1) :
    [0, p - 1, p + 1, 0, p - 1] ∈ (walksAux (E M) 3).map (fun w => w.map (· % m)) :=
  family_conv p m M hprime hp5 hp3 hm hm3 hlpf hmM h3M hodd (by omega)
