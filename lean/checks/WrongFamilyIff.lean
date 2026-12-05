import RowlandMod15
-- Negative control for T-0069: family_a_iff with the condition gcd (a + p + 1, m) = 1
-- dropped from the right side. False: h_{11,13}(65) = (13, 23, 25, 13, 23) is not in
-- P_4^195(65) (5 divides gcd (13 + 11 + 1, 65)), although 3 does not divide 65,
-- 11 < lpf (gcd (13, 65)) = 13 and 11 does not divide 195. CI requires this file to FAIL.
open RowlandMod15 in
theorem wrong_family_iff :
    [13 % 65, (13 + 11 - 1) % 65, (13 + 11 + 1) % 65, 13 % 65, (13 + 11 - 1) % 65] ∈
      (walksAux (E 195) 3).map (fun w => w.map (· % 65)) ↔
    ((65 % 3 = 0 → 13 % 3 = 2) ∧ 11 < lpf (Nat.gcd 13 65) ∧ 195 % 11 ≠ 0) := by
  have h := family_a_iff 11 65 195 13 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  rw [h]
  constructor
  · intro ⟨a, b, _, d⟩; exact ⟨a, b, d⟩
  · intro ⟨a, b, d⟩; exact ⟨a, b, by decide, d⟩
