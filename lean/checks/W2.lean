import RowlandMod15
-- Prints W2 so that checks/compare_w2.py can compare it with the set built in verify.py.
#eval IO.println (RowlandMod15.W2.map fun (a, b, d) => s!"{a},{b},{d}")
