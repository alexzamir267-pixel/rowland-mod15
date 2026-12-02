import RowlandMod15
-- Prints P_2(m) (the list P2 m of Distinct.lean) for m = 5, 7, 11, 13 so that checks/compare_sharpen.py can compare it with
-- projected(m, 2) of families/sharpen_mod3.py (T-0011, T-0012).
def showP (m : Nat) : String :=
  " ".intercalate ((RowlandMod15.P2 m).map fun w => ",".intercalate (w.map toString))

#eval do
  for m in [5, 7, 11, 13] do
    IO.println s!"{m}: {showP m}"
