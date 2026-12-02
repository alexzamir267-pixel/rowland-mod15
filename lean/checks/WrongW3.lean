import RowlandMod15
-- Negative control for T-0013: W_3(15) has 640 walks, not 639. CI requires this file to FAIL.
set_option maxRecDepth 20000 in
open RowlandMod15 in
example : (walksAux (E 15) 2).length = 639 := by decide +kernel
