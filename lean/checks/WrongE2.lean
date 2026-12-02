import RowlandMod15
-- Negative control for T-0010: (0, 4) is an edge of E(5) (5 -> 9), so this must FAIL.
example : (0, 4) ∉ RowlandMod15.E 5 := by decide +kernel
