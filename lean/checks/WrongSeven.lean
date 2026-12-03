import RowlandMod15
-- Negative control: a false variant of seven_forced (residue 5 instead of 6).
-- CI requires this file to FAIL to compile, showing the checker rejects wrong input.
open RowlandMod15 in
theorem wrong_seven (k : Nat) (hk : 1 ≤ k) (h0 : c k % 7 = 0) (h4 : c (k + 1) % 7 = 4) :
    c (k + 2) % 7 = 5 := by
  have := seven_forced k hk h0 h4
  omega
