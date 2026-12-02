import RowlandMod15.ObsBase
/-
T-0016, open rows (7, 2), (15, 3): observed windows within the certified prefix (proved-lean).
See `ObsBase.lean`.
-/
namespace RowlandMod15

theorem obs_mask_7_2 : maskOf 7 (winsR 7 2) = obsmask_7_2 := by decide +kernel

theorem obs_eq_7_2 : obsList 7 (winsR 7 2) (P2 7) = obsL_7_2 := by
  unfold obsList; rw [obs_mask_7_2]; decide +kernel

theorem obs_B_7_2 : (P2 7).all (fun w => w.length == 2 + 1 && w.all (· < 7)) = true := by
  decide +kernel

theorem miss_7_2 : ∀ w, w ∈ (P2 7).filter
    (fun w => !(maskOf 7 (winsR 7 2)).testBit (encR 7 w)) ↔ w ∈ ([[1, 1, 1], [1, 4, 2], [1, 6, 2], [1, 6, 4], [2, 2, 2], [2, 2, 3], [2, 3, 1], [2, 5, 5], [2, 5, 6], [3, 1, 6], [3, 4, 5], [4, 4, 5], [4, 5, 6], [5, 5, 5], [6, 2, 2], [6, 2, 5]] : List (List Nat)) := by
  rw [obs_mask_7_2]; exact mem_iff_of_all _ _ (by decide +kernel) (by decide +kernel)

/-- Row (m, k) = (7, 2) (proved-lean): within the first 2,866 states exactly 198 walks of the
bound occur as windows, and the walks of the bound that do not are exactly the ones listed. -/
theorem observed_7_2 : (∀ w, (∃ j, 1 ≤ j ∧ j + 2 ≤ 2866 ∧ win 7 (c j) 2 = w) ↔ w ∈ obsL_7_2) ∧
    obsL_7_2.length = 198 ∧ obsL_7_2.Nodup ∧
    ∀ w, (w ∈ P2 7 ∧ ¬ (∃ j, 1 ≤ j ∧ j + 2 ≤ 2866 ∧ win 7 (c j) 2 = w)) ↔ w ∈ ([[1, 1, 1], [1, 4, 2], [1, 6, 2], [1, 6, 4], [2, 2, 2], [2, 2, 3], [2, 3, 1], [2, 5, 5], [2, 5, 6], [3, 1, 6], [3, 4, 5], [4, 4, 5], [4, 5, 6], [5, 5, 5], [6, 2, 2], [6, 2, 5]] : List (List Nat)) := by
  have hiff := obs_row 7 2 (by decide) (by decide) _ (row_7_2) obs_B_7_2
  refine ⟨fun w => obs_eq_7_2 ▸ hiff w, by decide +kernel,
    obs_eq_7_2 ▸ obsList_nodup _ _ _ (P2_7_size.2.1), missing_sound 7 _ _ _ hiff _ miss_7_2⟩

theorem obs_mask_15_3 : maskOf 15 (winsR 15 3) = obsmask_15_3 := by decide +kernel

theorem obs_eq_15_3 : obsList 15 (winsR 15 3) (walksAux (E 15) 2) = obsL_15_3 := by
  unfold obsList; rw [obs_mask_15_3]; decide +kernel

theorem obs_B_15_3 : (walksAux (E 15) 2).all (fun w => w.length == 3 + 1 && w.all (· < 15)) = true := by
  decide +kernel

/-- Row (m, k) = (15, 3) (proved-lean): within the first 2,866 states exactly 465 walks of the
bound occur as windows. -/
theorem observed_15_3 : (∀ w, (∃ j, 1 ≤ j ∧ j + 3 ≤ 2866 ∧ win 15 (c j) 3 = w) ↔ w ∈ obsL_15_3) ∧
    obsL_15_3.length = 465 ∧ obsL_15_3.Nodup := by
  have hiff := obs_row 15 3 (by decide) (by decide) _ (row_15_3_upper) obs_B_15_3
  exact ⟨fun w => obs_eq_15_3 ▸ hiff w, by decide +kernel,
    obs_eq_15_3 ▸ obsList_nodup _ _ _ (row_15_3.2)⟩

end RowlandMod15
