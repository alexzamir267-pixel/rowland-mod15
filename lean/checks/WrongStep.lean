import RowlandMod15.PrefixTerms
-- Negative control for T-0014: 21 has least prime factor 3, so the step certificate "7" must be rejected. CI requires this file to FAIL.
example : RowlandMod15.stepOK RowlandMod15.certTree 21 (.small 7) = true := by decide +kernel
