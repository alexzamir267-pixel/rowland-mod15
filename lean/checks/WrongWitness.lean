import RowlandMod15.CoverBridge
-- Negative control for T-0015: witness indices that do not point at the claimed walks must be
-- rejected (row (3, 1) with every witness set to 0). CI requires this file to FAIL.
example : RowlandMod15.coverOK (RowlandMod15.wins 1 (RowlandMod15.resL.map (· % 3))) 13
    (RowlandMod15.walksAux (RowlandMod15.E 3) 0) [0, 0, 0] = true := by decide +kernel
