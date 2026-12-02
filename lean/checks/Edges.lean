import RowlandMod15
-- Prints E(m) for every odd m <= 105 so that checks/compare_edges.py can compare it
-- with candidate_edges(m) of families/window_coverage.py (T-0010).
def showEdges (m : Nat) : String :=
  " ".intercalate ((RowlandMod15.E m).map fun e => s!"{e.1},{e.2}")

#eval do
  for i in List.range 52 do
    let m := 2 * i + 3
    IO.println s!"{m}: {showEdges m}"
