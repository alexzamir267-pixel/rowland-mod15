import RowlandMod15.ObsBase
-- Negative control for T-0016: the edge (23, 15) mod 33 never occurs in the certified prefix, so
-- the claim that it is observed must be rejected (checks/Obs.lean evaluates the same terms and
-- compiles, so the failure comes from the false claim). CI requires this file to FAIL.
example : (RowlandMod15.obsList 33 (RowlandMod15.winsR 33 1)
    (RowlandMod15.walksAux (RowlandMod15.E 33) 0)).contains [23, 15] = true := by decide +kernel
