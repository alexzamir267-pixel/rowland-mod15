import RowlandMod15
-- Negative control for T-0018: W_2(5) minus T25 has three walks, not two. CI requires this
-- file to FAIL.
open RowlandMod15 in
example : ∀ w, (w ∈ walksAux (E 5) 1 ∧ w ∉ T25) ↔ w ∈ ([[0, 4, 0], [0, 4, 2]] : List (List Nat)) := by
  intro w
  unfold T25
  rw [mem_diff_filter]
  exact mem_iff_of_all_contains _ _ (by decide +kernel) (by decide +kernel) w
