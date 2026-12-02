import RowlandMod15.CoverBridge
-- Negative control for T-0015: the bridge check must reject a residue list with one wrong entry
-- (entry 5, which is c 6 mod 135135 = 45, replaced by 0). CI requires this file to FAIL.
example : ((RowlandMod15.states 5 RowlandMod15.prefixSteps).map (· % 135135) ==
    RowlandMod15.resL.set 5 0) = true := by decide +kernel
