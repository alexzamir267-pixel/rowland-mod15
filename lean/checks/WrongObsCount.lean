import RowlandMod15.ObsBase
-- Negative control for T-0016: the prefix shows 688 edges mod 105, not 689. CI requires this file to FAIL.
example : (RowlandMod15.obsList 105 (RowlandMod15.winsR 105 1)
    (RowlandMod15.walksAux (RowlandMod15.E 105) 0)).length = 689 := by decide +kernel
