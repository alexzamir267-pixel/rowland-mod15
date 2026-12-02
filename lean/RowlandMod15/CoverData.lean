import Lean
import RowlandMod15.PrefixTerms
import RowlandMod15.Windows
/-
T-0015: literal data for the window rows, computed at elaboration time.

`resL` lists c 1, ..., c 2866 mod 135135 = 27 * 5 * 7 * 11 * 13 (every modulus of Theorems 6
and 7 divides 135135), and `wit_m_k` gives, for each walk of the row (m, k), the index of a
window equal to it (the first one). The data are decoded again from `certificate.json` (as in
`PrefixTerms.lean`) and added as literal terms; nothing here is trusted. `CoverBridge.lean`
proves that `resL` agrees with the kernel-checked states, and `Coverage.lean` re-checks every
witness in the kernel.
-/
namespace RowlandMod15
open Lean Elab Command

/-- The rows: name suffix, modulus m, window length k and the target walks W. -/
def coverRows : List (String × Nat × Nat × List (List Nat)) :=
  [("3_1", 3, 1, walksAux (E 3) 0), ("3_2", 3, 2, walksAux (E 3) 1),
   ("3_3", 3, 3, walksAux (E 3) 2), ("5_1", 5, 1, walksAux (E 5) 0),
   ("7_1", 7, 1, walksAux (E 7) 0), ("9_1", 9, 1, walksAux (E 9) 0),
   ("9_2", 9, 2, walksAux (E 9) 1), ("11_1", 11, 1, walksAux (E 11) 0),
   ("13_1", 13, 1, walksAux (E 13) 0), ("15_1", 15, 1, walksAux (E 15) 0),
   ("15_2", 15, 2, walksAux (E 15) 1), ("21_1", 21, 1, walksAux (E 21) 0),
   ("27_1", 27, 1, walksAux (E 27) 0), ("T25", 5, 2, T25)]

elab "define_cover_data" : command => do
  let steps := parseSteps 3000 (unpackAll stepChunks)
  let R := (states 5 steps).map (· % 135135)
  defineLit `RowlandMod15.resL (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) (toExpr R)
  for (name, m, k, W) in coverRows do
    let V := wins k (R.map (· % m))
    let ws := W.map (fun w => V.findIdx (· == w))
    defineLit (Name.mkStr `RowlandMod15 ("wit_" ++ name))
      (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) (toExpr ws)

define_cover_data

end RowlandMod15
