import RowlandMod15.CoverBridge
/-
T-0015, rows (21, 1), (27, 1) of Theorem 6, and Theorem 7 (proved-lean).

For each row (m, k) closed at state N, `closed_m_k` states: the set of mod m windows of k + 1
consecutive states is exactly W_k(m) = `walksAux (E m) (k - 1)`; every walk of it occurs as a
window ending at a state <= N (`Covered m k N`); and not every walk occurs among windows ending
at a state <= N - 1, so N is least. The kernel checks one witness index per walk and one linear
pass for the last new window (`ok_m_k`). The rows are split over three modules
(`CoverageA`, `CoverageB`, `CoverageC`) to keep each Lean process small.
-/
namespace RowlandMod15

theorem ok_21_1 : coverOK (wins 1 (resL.map (· % 21))) 1228 (walksAux (E 21) 0) wit_21_1 = true := by
  decide +kernel

/-- Theorem 6, row (m, k) = (21, 1) (proved-lean): closed at state 1,229. -/
theorem closed_21_1 : (∀ w, (∃ j, 1 ≤ j ∧ win 21 (c j) 1 = w) ↔ w ∈ walksAux (E 21) 0) ∧
    Covered 21 1 1229 (walksAux (E 21) 0) ∧ ¬ Covered 21 1 1228 (walksAux (E 21) 0) :=
  row_cover 21 1 1228 (by decide) (by decide) (by decide) _
    (fun j hj => window_mem (by decide) 0 j hj) _ ok_21_1

theorem ok_27_1 : coverOK (wins 1 (resL.map (· % 27))) 2214 (walksAux (E 27) 0) wit_27_1 = true := by
  decide +kernel

/-- Theorem 6, row (m, k) = (27, 1) (proved-lean): closed at state 2,215. -/
theorem closed_27_1 : (∀ w, (∃ j, 1 ≤ j ∧ win 27 (c j) 1 = w) ↔ w ∈ walksAux (E 27) 0) ∧
    Covered 27 1 2215 (walksAux (E 27) 0) ∧ ¬ Covered 27 1 2214 (walksAux (E 27) 0) :=
  row_cover 27 1 2214 (by decide) (by decide) (by decide) _
    (fun j hj => window_mem (by decide) 0 j hj) _ ok_27_1

theorem ok_T25 : coverOK (wins 2 (resL.map (· % 5))) 2171 T25 wit_T25 = true := by
  decide +kernel

/-- Theorem 7 (proved-lean): the mod 5 windows of three consecutive states are exactly the 63
walks of T25, all occur by state 2,173, and not by state 2,172. -/
theorem theorem7_closed : (∀ w, (∃ j, 1 ≤ j ∧ win 5 (c j) 2 = w) ↔ w ∈ T25) ∧
    Covered 5 2 2173 T25 ∧ ¬ Covered 5 2 2172 T25 :=
  row_cover 5 2 2171 (by decide) (by decide) (by decide) _ theorem7_upper _ ok_T25

end RowlandMod15
