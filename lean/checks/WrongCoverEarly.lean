import RowlandMod15.CoverBridge
-- Negative control for T-0015: the 3 edges mod 3 are not all present by state 13 (the last one
-- first appears in the window ending at state 14). CI requires this file to FAIL.
example : RowlandMod15.coverOK (RowlandMod15.wins 1 (RowlandMod15.resL.map (· % 3))) 12
    (RowlandMod15.walksAux (RowlandMod15.E 3) 0) RowlandMod15.wit_3_1 = true := by decide +kernel
