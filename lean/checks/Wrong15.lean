import RowlandMod15
-- Negative control for T-0009: a wrong size for W2. CI requires this file to FAIL.
example : RowlandMod15.W2.length = 156 := by decide +kernel
