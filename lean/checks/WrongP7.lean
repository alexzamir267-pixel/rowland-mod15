import RowlandMod15
-- Negative control for T-0011: states 5, 9, 11 give the window (5, 2, 4) mod 7, so Praw 7 1
-- without it is too small. CI requires this file to FAIL.
set_option maxRecDepth 20000 in
open RowlandMod15 in
example : win 7 (c 1) 2 ∈ (Praw 7 1).filter (· != [5, 2, 4]) := by decide +kernel
