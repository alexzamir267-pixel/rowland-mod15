import RowlandMod15
-- Negative control for T-0021: the projection needs M / m odd. E(10) does not reduce into E(5)
-- (the edge (0, 1) of E(10) is a step by p = 2). CI requires this file to FAIL.
example : (RowlandMod15.E 10).all
    (fun e => (RowlandMod15.E 5).contains (e.1 % 5, e.2 % 5)) = true := by decide +kernel
