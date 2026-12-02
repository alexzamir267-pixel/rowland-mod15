import RowlandMod15.Basic
/-
T-0009: the upper bound in the mod 15 triple theorem (Theorem 5 of
paper/residue-windows.md), checked by the Lean kernel: every window of three
consecutive states, reduced mod 15, lies in the explicit 157-element set W2.
The lower bound (all 157 triples occur by state 2,866) stays computational
(verify.py with certificate.json).
-/
namespace RowlandMod15

/-- Units modulo 15. -/
def units15 : List Nat := [1, 2, 4, 7, 8, 11, 13, 14]

/-- The candidate edge set E(15), built as in verify.py. -/
def E15 : List (Nat × Nat) :=
  (List.range 15).flatMap fun r =>
    if r % 3 = 1 then []
    else if r % 3 = 0 then [(r, (r + 2) % 15)]
    else if r % 5 = 0 then [(r, (r + 4) % 15)]
    else units15.map fun u => (r, (r + u + 14) % 15)

/-- Two-edge walks in E(15). -/
def W2 : List (Nat × Nat × Nat) :=
  E15.flatMap fun e => (E15.filter fun f => f.1 == e.2).map fun f => (e.1, e.2, f.2)

theorem E15_length : E15.length = 38 := by decide
theorem W2_length : W2.length = 157 := by decide +kernel
theorem W2_nodup : W2.Nodup := by decide +kernel

theorem E15_of_three_all :
    ((List.range 15).all fun r => !(r % 3 == 0) || (E15.contains (r, (r + 2) % 15))) = true := by
  decide
theorem E15_of_five_all :
    ((List.range 15).all fun r =>
      !(r % 3 == 2 && r % 5 == 0) || E15.contains (r, (r + 4) % 15)) = true := by
  decide
theorem E15_of_unit_all :
    ((List.range 15).all fun r => (List.range 15).all fun u =>
      !(r % 3 == 2 && r % 5 != 0 && u % 3 != 0 && u % 5 != 0) ||
        E15.contains (r, (r + u + 14) % 15)) = true := by
  decide

theorem E15_of_three (r : Nat) (hr : r < 15) (h : r % 3 = 0) : (r, (r + 2) % 15) ∈ E15 := by
  have := List.all_eq_true.mp E15_of_three_all r (List.mem_range.mpr hr)
  simp [h] at this
  exact this
theorem E15_of_five (r : Nat) (hr : r < 15) (h3 : r % 3 = 2) (h5 : r % 5 = 0) :
    (r, (r + 4) % 15) ∈ E15 := by
  have := List.all_eq_true.mp E15_of_five_all r (List.mem_range.mpr hr)
  simp [h3, h5] at this
  exact this
theorem E15_of_unit (r : Nat) (hr : r < 15) (u : Nat) (hu : u < 15) (h3 : r % 3 = 2)
    (h5 : r % 5 ≠ 0) (hu3 : u % 3 ≠ 0) (hu5 : u % 5 ≠ 0) : (r, (r + u + 14) % 15) ∈ E15 := by
  have := List.all_eq_true.mp
    (List.all_eq_true.mp E15_of_unit_all r (List.mem_range.mpr hr)) u (List.mem_range.mpr hu)
  simp [h3, h5, hu3, hu5] at this
  exact this

/-- Every step from an admissible integer is an edge of E(15). -/
theorem edge_mem {n : Nat} (h : Inv n) : (n % 15, step n % 15) ∈ E15 := by
  obtain ⟨h5, hodd, h3⟩ := h
  have hn2 : 2 ≤ n := by omega
  have hp2 := (lpf_spec n hn2).2.1
  rcases h3 with h0 | h2
  · have hs : step n = n + 2 := by unfold step; rw [lpf_eq_three hn2 hodd h0]; omega
    have := E15_of_three (n % 15) (Nat.mod_lt _ (by decide)) (by omega)
    rw [hs]
    have e : (n + 2) % 15 = (n % 15 + 2) % 15 := by omega
    rw [e]; exact this
  · by_cases h5' : n % 5 = 0
    · have hs : step n = n + 4 := by
        unfold step; rw [lpf_eq_five hn2 hodd (by omega) h5']; omega
      have := E15_of_five (n % 15) (Nat.mod_lt _ (by decide)) (by omega) (by omega)
      rw [hs]
      have e : (n + 4) % 15 = (n % 15 + 4) % 15 := by omega
      rw [e]; exact this
    · have hp3 := lpf_mod_ne (q := 3) hn2 (by omega)
      have hp5 := lpf_mod_ne (q := 5) hn2 h5'
      have := E15_of_unit (n % 15) (Nat.mod_lt _ (by decide)) (lpf n % 15)
        (Nat.mod_lt _ (by decide)) (by omega) (by omega) (by omega) (by omega)
      have e : step n % 15 = (n % 15 + lpf n % 15 + 14) % 15 := by unfold step; omega
      rw [e]; exact this

theorem walk_mem {a b d : Nat} (h1 : (a, b) ∈ E15) (h2 : (b, d) ∈ E15) : (a, b, d) ∈ W2 := by
  unfold W2
  rw [List.mem_flatMap]
  refine ⟨(a, b), h1, ?_⟩
  rw [List.mem_map]
  exact ⟨(b, d), List.mem_filter.mpr ⟨h2, by simp⟩, rfl⟩

/-- Upper bound of Theorem 5 (proved-lean): every mod 15 window of length 2 lies in W2,
a set of exactly 157 triples. -/
theorem theorem5_upper (k : Nat) (hk : 1 ≤ k) :
    (c k % 15, c (k + 1) % 15, c (k + 2) % 15) ∈ W2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact walk_mem (edge_mem (s_inv j)) (edge_mem (step_inv (s_inv j)))

end RowlandMod15
