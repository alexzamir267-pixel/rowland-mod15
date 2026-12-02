import RowlandMod15
-- Negative control for T-0010: T25 without (0, 4, 1) is too small, since states
-- 5, 9, 11 give the window (0, 4, 1) mod 5. CI requires this file to FAIL.
open RowlandMod15 in
example : win 5 (c 1) 2 ∈ T25.erase [0, 4, 1] := by decide +kernel
