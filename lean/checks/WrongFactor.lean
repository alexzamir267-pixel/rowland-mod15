import RowlandMod15.PrefixTerms
-- Negative control for T-0014: a Lucas certificate for 7 with the wrong factorization 6 = 2 * 3^2. CI requires this file to FAIL.
example : RowlandMod15.certOK RowlandMod15.certTree (7, 3, [(2, 1, 0), (3, 2, 0)]) = true := by decide +kernel
