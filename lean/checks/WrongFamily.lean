import RowlandMod15
-- Negative control: family_forced claimed without the hypothesis p % 3 = 2. False for
-- admissible integers: p = 7, m = 11, n = 77 gives n = 0, step n = 6 and
-- step (step n) = 165 = 0 (mod 11), not 8 (see Family.lean). CI requires this file to
-- FAIL to compile.
open RowlandMod15 in
theorem wrong_family (p m k : Nat) (hp5 : 5 ≤ p) (hm : p + 2 ≤ m) (hk : 1 ≤ k)
    (h0 : c k % m = 0) (h1 : c (k + 1) % m = (p - 1) % m) :
    c (k + 2) % m = (p + 1) % m := by
  exact family_forced p m k hp5 (by omega) hm hk h0 h1
