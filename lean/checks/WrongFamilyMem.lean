import RowlandMod15
-- Negative control for T-0067: family_a_mem applied without gcd (a + p + 1, m) = 1.
-- False: h_{11,13}(65) = (13, 23, 25, 13, 23) is not in P_4^195(65), since 5 divides
-- gcd (13 + 11 + 1, 65) = 5 (claim 30). CI requires this file to FAIL to compile.
open RowlandMod15 in
theorem wrong_family_mem :
    [13 % 65, (13 + 11 - 1) % 65, (13 + 11 + 1) % 65, 13 % 65, (13 + 11 - 1) % 65] ∈
      (walksAux (E 195) 3).map (fun w => w.map (· % 65)) :=
  family_a_mem 11 65 195 13 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
