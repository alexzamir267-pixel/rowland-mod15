import RowlandMod15
-- Negative control for T-0012: repeating the first successor of each r must be detected by
-- the per-row distinctness check used for E(105). CI requires this file to FAIL.
open RowlandMod15 in
example : ((List.range 105).all fun r => nodupB (succs 105 r ++ (succs 105 r).take 1)) = true := by
  decide +kernel
