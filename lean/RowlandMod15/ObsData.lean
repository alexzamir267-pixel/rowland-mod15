import Lean
import RowlandMod15.CoverData
import RowlandMod15.Observed
import RowlandMod15.Distinct
/-
T-0016: the bit mask `obsmask_m_k` and the observed walks `obsL_m_k` of each open row,
computed at elaboration time from `certificate.json` (as in `CoverData.lean`) and added as
literal terms. Nothing here is trusted: `ObsA.lean`, `ObsB.lean` and `ObsC.lean` check in the
kernel that they equal `maskOf` and `obsList` of the kernel-checked windows.
-/
namespace RowlandMod15
open Lean Elab Command

/-- The open rows: name suffix, modulus m, window length k and the bound B. -/
def obsRows : List (String × Nat × Nat × List (List Nat)) :=
  [("33_1", 33, 1, walksAux (E 33) 0), ("39_1", 39, 1, walksAux (E 39) 0),
   ("45_1", 45, 1, walksAux (E 45) 0), ("105_1", 105, 1, walksAux (E 105) 0),
   ("7_2", 7, 2, P2 7), ("15_3", 15, 3, walksAux (E 15) 2)]

elab "define_obs_data" : command => do
  let steps := parseSteps 3000 (unpackAll stepChunks)
  let R := (states 5 steps).map (· % 135135)
  for (name, m, k, B) in obsRows do
    let V := wins k (R.map (· % m))
    let O := obsList m V B
    defineLit (Name.mkStr `RowlandMod15 ("obsmask_" ++ name)) (mkConst ``Nat) (toExpr (maskOf m V))
    defineLit (Name.mkStr `RowlandMod15 ("obsL_" ++ name))
      (mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``List [.zero]) (mkConst ``Nat))) (toExpr O)

define_obs_data

end RowlandMod15
