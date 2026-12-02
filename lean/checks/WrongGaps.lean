import RowlandMod15
-- Negative control for T-0018: (0, 4, 2) IS a walk of E(5) (it is one of the three walks
-- T25 removes), so this variant of `not_mem_W2_5_043` is false. CI requires this file to FAIL.
open RowlandMod15 in
example : [0, 4, 2] ∉ walksAux (E 5) 1 := by
  intro h
  have : (walksAux (E 5) 1).contains [0, 4, 2] = true := List.contains_iff_mem.mpr h
  revert this
  decide +kernel
