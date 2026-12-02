import RowlandMod15.CoverData
import RowlandMod15.Prefix
/-
T-0015: the literal residue list `resL` agrees with the replayed orbit (proved-lean).
Entry i of `resL` is c (i + 1) mod 135135 for i <= 2865, so for every m dividing 135135,
entry i of `resL.map (· % m)` is c (i + 1) mod m (`resL_mod`).
-/
namespace RowlandMod15

theorem resL_check : ((states 5 prefixSteps).map (· % 135135) == resL) = true := by
  decide +kernel

theorem resL_length : resL.length = 2866 := by decide +kernel

theorem resL_get (i : Nat) (hi : i < resL.length) : resL[i]? = some (c (i + 1) % 135135) := by
  rw [resL_length] at hi
  have e := eq_of_beq resL_check
  have hs : (states 5 prefixSteps).length = 2866 := by
    rw [states_length, steps_length]
  rw [← e, List.getElem?_map, List.getElem?_eq_getElem (by omega)]
  have h := prefix_states i (by omega)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at h
  simp only [Option.getD_some] at h
  rw [h]
  rfl

theorem resL_mod (m : Nat) (hm : m ∣ 135135) (i : Nat) (hi : i < (resL.map (· % m)).length) :
    (resL.map (· % m))[i]? = some (c (i + 1) % m) := by
  rw [List.length_map] at hi
  rw [List.getElem?_map, resL_get i hi]
  simp only [Option.map_some]
  rw [Nat.mod_mod_of_dvd _ hm]

/-- Window i of the residues mod m is the orbit window at state i + 1, for i + k <= 2865. -/
theorem wins_resL (m k : Nat) (hm : m ∣ 135135) (i : Nat) (hi : i + k ≤ 2865) :
    (wins k (resL.map (· % m)))[i]? = some (win m (c (i + 1)) k) :=
  wins_eq_win m k _ (resL_mod m hm) i (by rw [List.length_map, resL_length]; omega)

/-- A Boolean row check gives a closed row (see `row_closed`). -/
theorem row_cover (m k n : Nat) (hd : m ∣ 135135) (hn : 1 ≤ n) (hnk : n + k ≤ 2866)
    (W : List (List Nat)) (hup : ∀ j, 1 ≤ j → win m (c j) k ∈ W) (ws : List Nat)
    (h : coverOK (wins k (resL.map (· % m))) n W ws = true) :
    (∀ w, (∃ j, 1 ≤ j ∧ win m (c j) k = w) ↔ w ∈ W) ∧
      Covered m k (n + k) W ∧ ¬ Covered m k (n + k - 1) W :=
  row_closed m k n hn _ (fun i hi => wins_resL m k hd i (by omega)) W hup ws h

theorem win15_eq (i a b d : Nat) (h : win 15 (c (i + 1)) 2 = [a, b, d]) :
    (c (i + 1) % 15, c (i + 2) % 15, c (i + 3) % 15) = (a, b, d) := by
  have hw : win 15 (c (i + 1)) 2 = [c (i + 1) % 15, c (i + 1 + 1) % 15, c (i + 1 + 2) % 15] := rfl
  rw [hw] at h
  simp only [List.cons.injEq] at h
  obtain ⟨h1, h2, h3, -⟩ := h
  rw [h1, ← h2, ← h3]

end RowlandMod15
