import RowlandMod15.CoverBridge
-- Negative control for T-0015: claiming that row (3, 1) closes at state 15 instead of 14 must be
-- rejected, because the window ending at state 15 already occurred earlier. CI requires this file to FAIL.
example : RowlandMod15.coverOK (RowlandMod15.wins 1 (RowlandMod15.resL.map (· % 3))) 14
    (RowlandMod15.walksAux (RowlandMod15.E 3) 0) RowlandMod15.wit_3_1 = true := by decide +kernel
