import RowlandMod15
-- Negative control: window_forced claimed for m >= 5. False at m = 5 (c 1 = 5, c 2 = 9,
-- c 3 = 11, and 11 % 5 = 1). CI requires this file to FAIL to compile.
open RowlandMod15 in
theorem wrong_window (p k : Nat) (hp : 5 ≤ p) (hk : 1 ≤ k) (h0 : c k % p = 0)
    (h4 : c (k + 1) % p = 4) : c (k + 2) % p = 6 := by
  exact window_forced p k (by omega) hk h0 h4
