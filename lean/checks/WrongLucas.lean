import RowlandMod15.PrefixTerms
-- Negative control for T-0014: 15 = 3 * 5 with a Lucas certificate that has a correct factorization 14 = 2 * 7 must be rejected. CI requires this file to FAIL.
example : RowlandMod15.certOK RowlandMod15.certTree (15, 2, [(2, 1, 0), (7, 1, 1)]) = true := by decide +kernel
