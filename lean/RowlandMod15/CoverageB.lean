import RowlandMod15.CoverBridge
/-
T-0015, rows (13, 1), (15, 1), (15, 2) of Theorem 6, and minimality in Theorem 5 (proved-lean).

For each row (m, k) closed at state N, `closed_m_k` states: the set of mod m windows of k + 1
consecutive states is exactly W_k(m) = `walksAux (E m) (k - 1)`; every walk of it occurs as a
window ending at a state <= N (`Covered m k N`); and not every walk occurs among windows ending
at a state <= N - 1, so N is least. The kernel checks one witness index per walk and one linear
pass for the last new window (`ok_m_k`). The rows are split over three modules
(`CoverageA`, `CoverageB`, `CoverageC`) to keep each Lean process small.
-/
namespace RowlandMod15

theorem ok_13_1 : coverOK (wins 1 (resL.map (· % 13))) 1728 (walksAux (E 13) 0) wit_13_1 = true := by
  decide +kernel

/-- Theorem 6, row (m, k) = (13, 1) (proved-lean): closed at state 1,729. -/
theorem closed_13_1 : (∀ w, (∃ j, 1 ≤ j ∧ win 13 (c j) 1 = w) ↔ w ∈ walksAux (E 13) 0) ∧
    Covered 13 1 1729 (walksAux (E 13) 0) ∧ ¬ Covered 13 1 1728 (walksAux (E 13) 0) :=
  row_cover 13 1 1728 (by decide) (by decide) (by decide) _
    (fun j hj => window_mem (by decide) 0 j hj) _ ok_13_1

theorem ok_15_1 : coverOK (wins 1 (resL.map (· % 15))) 503 (walksAux (E 15) 0) wit_15_1 = true := by
  decide +kernel

/-- Theorem 6, row (m, k) = (15, 1) (proved-lean): closed at state 504. -/
theorem closed_15_1 : (∀ w, (∃ j, 1 ≤ j ∧ win 15 (c j) 1 = w) ↔ w ∈ walksAux (E 15) 0) ∧
    Covered 15 1 504 (walksAux (E 15) 0) ∧ ¬ Covered 15 1 503 (walksAux (E 15) 0) :=
  row_cover 15 1 503 (by decide) (by decide) (by decide) _
    (fun j hj => window_mem (by decide) 0 j hj) _ ok_15_1

theorem ok_15_2 : coverOK (wins 2 (resL.map (· % 15))) 2864 (walksAux (E 15) 1) wit_15_2 = true := by
  decide +kernel

/-- Theorem 6, row (m, k) = (15, 2) (proved-lean): closed at state 2,866. -/
theorem closed_15_2 : (∀ w, (∃ j, 1 ≤ j ∧ win 15 (c j) 2 = w) ↔ w ∈ walksAux (E 15) 1) ∧
    Covered 15 2 2866 (walksAux (E 15) 1) ∧ ¬ Covered 15 2 2865 (walksAux (E 15) 1) :=
  row_cover 15 2 2864 (by decide) (by decide) (by decide) _
    (fun j hj => window_mem (by decide) 1 j hj) _ ok_15_2

theorem last_15_2 : (wins 2 (resL.map (· % 15)))[2863]? = some [14, 2, 5] := by decide +kernel

/-- Minimality in Theorem 5 (proved-lean): the triple (14, 2, 5) is not a mod 15 window
c k, c (k+1), c (k+2) for any k <= 2863; it occurs at k = 2864 (ending at state 2,866). -/
theorem theorem5_minimal : (c 2864 % 15, c 2865 % 15, c 2866 % 15) = (14, 2, 5) ∧
    ∀ k, 1 ≤ k → k ≤ 2863 → (c k % 15, c (k + 1) % 15, c (k + 2) % 15) ≠ (14, 2, 5) := by
  have hmin := (cover_sound 15 2 2864 (by decide) _
    (fun i hi => wins_resL 15 2 (by decide) i (by omega)) _ _ ok_15_2).2
  -- the literal 2863 + 1 is rewritten to 2864 explicitly: unifying c (2863 + 1) with c 2864
  -- by unfolding would make Lean evaluate the orbit
  have hlast : win 15 (c 2864) 2 = [14, 2, 5] := by
    have h := wins_resL 15 2 (by decide) 2863 (by decide)
    rw [last_15_2, show (2863 : Nat) + 1 = 2864 from rfl] at h
    exact (Option.some.inj h).symm
  refine ⟨?_, fun k hk hk2 heq => ?_⟩
  · have h := win15_eq 2863 14 2 5 (by rw [show (2863 : Nat) + 1 = 2864 from rfl]; exact hlast)
    rw [show (2863 : Nat) + 1 = 2864 from rfl, show (2863 : Nat) + 2 = 2865 from rfl,
      show (2863 : Nat) + 3 = 2866 from rfl] at h
    exact h
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    apply hmin (i + 1) hk (by omega)
    rw [hlast]
    show [c (i + 1) % 15, c (i + 1 + 1) % 15, c (i + 1 + 2) % 15] = [14, 2, 5]
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2, h3⟩ := heq
    rw [h1, h2, h3]

end RowlandMod15
