import RowlandMod15.General
/-
T-0013: distinctness of walk lists from distinctness of the edge list, for every length.
`walksAux_nodup` turns the size theorems for W_k(m) into a length computation plus the
distinctness of E(m), avoiding a quadratic distinctness check over the walks themselves.
It closes the last computed bound size among the STATUS.md rows: |W_3(15)| = 640.
-/
namespace RowlandMod15

/-- Every walk in `walksAux E k` is nonempty and starts at the source of an edge. -/
theorem walksAux_head {E : List (Nat × Nat)} :
    ∀ k w, w ∈ walksAux E k → ∃ e ∈ E, w.head? = some e.1 := by
  intro k
  cases k with
  | zero =>
    intro w hw
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
    exact ⟨e, he, rfl⟩
  | succ k =>
    intro w hw
    unfold walksAux at hw
    obtain ⟨e, he, hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
    exact ⟨e, he, rfl⟩

/-- If the edge list has no repeats, neither has the list of walks with k + 1 edges. -/
theorem walksAux_nodup {E : List (Nat × Nat)} (hE : E.Nodup) : ∀ k, (walksAux E k).Nodup := by
  intro k
  induction k with
  | zero =>
    unfold walksAux List.Nodup
    rw [List.pairwise_map]
    refine hE.imp fun hne e => hne ?_
    simp only [List.cons.injEq, and_true] at e
    exact Prod.ext e.1 e.2
  | succ k ih =>
    unfold walksAux List.Nodup
    rw [List.pairwise_flatMap]
    constructor
    · intro e _
      rw [List.pairwise_map]
      exact (ih.filter _).imp fun hne h => hne (List.cons.inj h).2
    · refine hE.imp ?_
      intro e e' hne x hx y hy hxy
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hy
      have h1 := (List.mem_filter.mp hw).2
      have h2 := (List.mem_filter.mp hw').2
      obtain ⟨ha, hww⟩ := List.cons.inj hxy
      subst hww
      have hb : some e.2 = some e'.2 := by
        rw [← beq_iff_eq.mp h1, ← beq_iff_eq.mp h2]
      exact hne (Prod.ext ha (Option.some.inj hb))

theorem E15_nodup : (E 15).Nodup := nodup_of_code codeP (by decide +kernel)

/-- The (15, 3) row of STATUS.md: the bound set W_3(15) has exactly 640 distinct walks. -/
theorem row_15_3 : (walksAux (E 15) 2).length = 640 ∧ (walksAux (E 15) 2).Nodup :=
  ⟨by decide +kernel, walksAux_nodup E15_nodup 2⟩

/-- Upper bound of the (15, 3) row (proved-lean): every mod 15 window of four consecutive
states is one of these 640 walks. -/
theorem row_15_3_upper (j : Nat) (hj : 1 ≤ j) : win 15 (c j) 3 ∈ walksAux (E 15) 2 :=
  window_mem (by decide) 2 j hj

end RowlandMod15
