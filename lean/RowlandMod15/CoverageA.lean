import RowlandMod15.CoverBridge
/-
T-0015, rows (3, 1), (3, 2), (3, 3), (5, 1), (7, 1), (9, 1), (9, 2), (11, 1) of Theorem 6 (proved-lean).

For each row (m, k) closed at state N, `closed_m_k` states: the set of mod m windows of k + 1
consecutive states is exactly W_k(m) = `walksAux (E m) (k - 1)`; every walk of it occurs as a
window ending at a state <= N (`Covered m k N`); and not every walk occurs among windows ending
at a state <= N - 1, so N is least. The kernel checks one witness index per walk and one linear
pass for the last new window (`ok_m_k`). The rows are split over three modules
(`CoverageA`, `CoverageB`, `CoverageC`) to keep each Lean process small.
-/
namespace RowlandMod15

theorem ok_3_1 : coverOK (wins 1 (resL.map (· % 3))) 13 (walksAux (E 3) 0) wit_3_1 = true := by
  decide +kernel

/-- Theorem 6, row (m, k) = (3, 1) (proved-lean): closed at state 14. -/
theorem closed_3_1 : (∀ w, (∃ j, 1 ≤ j ∧ win 3 (c j) 1 = w) ↔ w ∈ walksAux (E 3) 0) ∧
    Covered 3 1 14 (walksAux (E 3) 0) ∧ ¬ Covered 3 1 13 (walksAux (E 3) 0) :=
  row_cover 3 1 13 (by decide) (by decide) (by decide) _
    (fun j hj => window_mem (by decide) 0 j hj) _ ok_3_1

theorem ok_3_2 : coverOK (wins 2 (resL.map (· % 3))) 52 (walksAux (E 3) 1) wit_3_2 = true := by
  decide +kernel

/-- Theorem 6, row (m, k) = (3, 2) (proved-lean): closed at state 54. -/
theorem closed_3_2 : (∀ w, (∃ j, 1 ≤ j ∧ win 3 (c j) 2 = w) ↔ w ∈ walksAux (E 3) 1) ∧
    Covered 3 2 54 (walksAux (E 3) 1) ∧ ¬ Covered 3 2 53 (walksAux (E 3) 1) :=
  row_cover 3 2 52 (by decide) (by decide) (by decide) _
    (fun j hj => window_mem (by decide) 1 j hj) _ ok_3_2

theorem ok_3_3 : coverOK (wins 3 (resL.map (· % 3))) 132 (walksAux (E 3) 2) wit_3_3 = true := by
  decide +kernel

/-- Theorem 6, row (m, k) = (3, 3) (proved-lean): closed at state 135. -/
theorem closed_3_3 : (∀ w, (∃ j, 1 ≤ j ∧ win 3 (c j) 3 = w) ↔ w ∈ walksAux (E 3) 2) ∧
    Covered 3 3 135 (walksAux (E 3) 2) ∧ ¬ Covered 3 3 134 (walksAux (E 3) 2) :=
  row_cover 3 3 132 (by decide) (by decide) (by decide) _
    (fun j hj => window_mem (by decide) 2 j hj) _ ok_3_3

theorem ok_5_1 : coverOK (wins 1 (resL.map (· % 5))) 126 (walksAux (E 5) 0) wit_5_1 = true := by
  decide +kernel

/-- Theorem 6, row (m, k) = (5, 1) (proved-lean): closed at state 127. -/
theorem closed_5_1 : (∀ w, (∃ j, 1 ≤ j ∧ win 5 (c j) 1 = w) ↔ w ∈ walksAux (E 5) 0) ∧
    Covered 5 1 127 (walksAux (E 5) 0) ∧ ¬ Covered 5 1 126 (walksAux (E 5) 0) :=
  row_cover 5 1 126 (by decide) (by decide) (by decide) _
    (fun j hj => window_mem (by decide) 0 j hj) _ ok_5_1

theorem ok_7_1 : coverOK (wins 1 (resL.map (· % 7))) 517 (walksAux (E 7) 0) wit_7_1 = true := by
  decide +kernel

/-- Theorem 6, row (m, k) = (7, 1) (proved-lean): closed at state 518. -/
theorem closed_7_1 : (∀ w, (∃ j, 1 ≤ j ∧ win 7 (c j) 1 = w) ↔ w ∈ walksAux (E 7) 0) ∧
    Covered 7 1 518 (walksAux (E 7) 0) ∧ ¬ Covered 7 1 517 (walksAux (E 7) 0) :=
  row_cover 7 1 517 (by decide) (by decide) (by decide) _
    (fun j hj => window_mem (by decide) 0 j hj) _ ok_7_1

theorem ok_9_1 : coverOK (wins 1 (resL.map (· % 9))) 182 (walksAux (E 9) 0) wit_9_1 = true := by
  decide +kernel

/-- Theorem 6, row (m, k) = (9, 1) (proved-lean): closed at state 183. -/
theorem closed_9_1 : (∀ w, (∃ j, 1 ≤ j ∧ win 9 (c j) 1 = w) ↔ w ∈ walksAux (E 9) 0) ∧
    Covered 9 1 183 (walksAux (E 9) 0) ∧ ¬ Covered 9 1 182 (walksAux (E 9) 0) :=
  row_cover 9 1 182 (by decide) (by decide) (by decide) _
    (fun j hj => window_mem (by decide) 0 j hj) _ ok_9_1

theorem ok_9_2 : coverOK (wins 2 (resL.map (· % 9))) 1415 (walksAux (E 9) 1) wit_9_2 = true := by
  decide +kernel

/-- Theorem 6, row (m, k) = (9, 2) (proved-lean): closed at state 1,417. -/
theorem closed_9_2 : (∀ w, (∃ j, 1 ≤ j ∧ win 9 (c j) 2 = w) ↔ w ∈ walksAux (E 9) 1) ∧
    Covered 9 2 1417 (walksAux (E 9) 1) ∧ ¬ Covered 9 2 1416 (walksAux (E 9) 1) :=
  row_cover 9 2 1415 (by decide) (by decide) (by decide) _
    (fun j hj => window_mem (by decide) 1 j hj) _ ok_9_2

theorem ok_11_1 : coverOK (wins 1 (resL.map (· % 11))) 1228 (walksAux (E 11) 0) wit_11_1 = true := by
  decide +kernel

/-- Theorem 6, row (m, k) = (11, 1) (proved-lean): closed at state 1,229. -/
theorem closed_11_1 : (∀ w, (∃ j, 1 ≤ j ∧ win 11 (c j) 1 = w) ↔ w ∈ walksAux (E 11) 0) ∧
    Covered 11 1 1229 (walksAux (E 11) 0) ∧ ¬ Covered 11 1 1228 (walksAux (E 11) 0) :=
  row_cover 11 1 1228 (by decide) (by decide) (by decide) _
    (fun j hj => window_mem (by decide) 0 j hj) _ ok_11_1

end RowlandMod15
