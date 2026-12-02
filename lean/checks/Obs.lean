import RowlandMod15.ObsBase
-- Positive control matching WrongObsMissing.lean and WrongObsCount.lean: the edge (5, 9) mod 33
-- (states 5, 9) is observed, and 688 edges mod 105 are. CI requires this file to compile.
example : (RowlandMod15.obsList 33 (RowlandMod15.winsR 33 1)
    (RowlandMod15.walksAux (RowlandMod15.E 33) 0)).contains [5, 9] = true := by decide +kernel
example : (RowlandMod15.obsList 105 (RowlandMod15.winsR 105 1)
    (RowlandMod15.walksAux (RowlandMod15.E 105) 0)).length = 688 := by decide +kernel
