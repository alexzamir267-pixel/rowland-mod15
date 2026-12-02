import RowlandMod15
-- Negative control for T-0012: P2 7 has 214 elements, not 213. CI requires this file to FAIL.
set_option maxRecDepth 20000 in
open RowlandMod15 in
example : (P2 7).length = 213 := by decide +kernel
