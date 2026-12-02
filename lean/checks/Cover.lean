import RowlandMod15.CoverBridge
-- Positive control matching the negative controls WrongCover*.lean and WrongWitness.lean: CI requires this file to compile.
example : RowlandMod15.coverOK (RowlandMod15.wins 1 (RowlandMod15.resL.map (· % 3))) 13
    (RowlandMod15.walksAux (RowlandMod15.E 3) 0) RowlandMod15.wit_3_1 = true := by decide +kernel
