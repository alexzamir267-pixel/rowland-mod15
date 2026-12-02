import RowlandMod15
-- Negative control: a false variant of Theorem 7 (residue 2 instead of 1).
-- CI requires this file to FAIL to compile, showing the checker rejects wrong input.
open RowlandMod15 in
theorem wrong (k : Nat) (hk : 1 ≤ k) (h0 : c k % 5 = 0) (h4 : c (k + 1) % 5 = 4) :
    c (k + 2) % 5 = 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have := exclusion_step (s_inv j) h0 h4
  omega
