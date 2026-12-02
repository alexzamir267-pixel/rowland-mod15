import RowlandMod15.PrefixTerms
-- Positive control for the negative controls above: the genuine certificate of 7 is accepted.
example : RowlandMod15.certOK RowlandMod15.certTree (7, 3, [(2, 1, 0), (3, 1, 0)]) = true := by decide +kernel
example : RowlandMod15.stepOK RowlandMod15.certTree 21 (.small 3) = true := by decide +kernel
