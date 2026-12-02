import RowlandMod15
-- Negative control for T-0010: a wrong size for E(5) (true size 18). CI requires this file to FAIL.
example : (RowlandMod15.E 5).length = 17 := by decide +kernel
