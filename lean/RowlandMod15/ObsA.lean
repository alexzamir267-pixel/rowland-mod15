import RowlandMod15.ObsBase
/-
T-0016, open rows (33, 1), (39, 1), (45, 1): observed windows within the certified prefix (proved-lean).
See `ObsBase.lean`.
-/
namespace RowlandMod15

theorem obs_mask_33_1 : maskOf 33 (winsR 33 1) = obsmask_33_1 := by decide +kernel

theorem obs_eq_33_1 : obsList 33 (winsR 33 1) (walksAux (E 33) 0) = obsL_33_1 := by
  unfold obsList; rw [obs_mask_33_1]; decide +kernel

theorem obs_B_33_1 : (walksAux (E 33) 0).all (fun w => w.length == 1 + 1 && w.all (· < 33)) = true := by
  decide +kernel

theorem miss_33_1 : ∀ w, w ∈ (walksAux (E 33) 0).filter
    (fun w => !(maskOf 33 (winsR 33 1)).testBit (encR 33 w)) ↔ w ∈ ([[23, 15], [32, 24], [32, 26]] : List (List Nat)) := by
  rw [obs_mask_33_1]; exact mem_iff_of_all _ _ (by decide +kernel) (by decide +kernel)

/-- Row (m, k) = (33, 1) (proved-lean): within the first 2,866 states exactly 211 walks of the
bound occur as windows, and the walks of the bound that do not are exactly the ones listed. -/
theorem observed_33_1 : (∀ w, (∃ j, 1 ≤ j ∧ j + 1 ≤ 2866 ∧ win 33 (c j) 1 = w) ↔ w ∈ obsL_33_1) ∧
    obsL_33_1.length = 211 ∧ obsL_33_1.Nodup ∧
    ∀ w, (w ∈ walksAux (E 33) 0 ∧ ¬ (∃ j, 1 ≤ j ∧ j + 1 ≤ 2866 ∧ win 33 (c j) 1 = w)) ↔ w ∈ ([[23, 15], [32, 24], [32, 26]] : List (List Nat)) := by
  have hiff := obs_row 33 1 (by decide) (by decide) _ (fun j hj => window_mem (by decide) 0 j hj) obs_B_33_1
  refine ⟨fun w => obs_eq_33_1 ▸ hiff w, by decide +kernel,
    obs_eq_33_1 ▸ obsList_nodup _ _ _ (walksAux_nodup E33_size.2 0), missing_sound 33 _ _ _ hiff _ miss_33_1⟩

theorem obs_mask_39_1 : maskOf 39 (winsR 39 1) = obsmask_39_1 := by decide +kernel

theorem obs_eq_39_1 : obsList 39 (winsR 39 1) (walksAux (E 39) 0) = obsL_39_1 := by
  unfold obsList; rw [obs_mask_39_1]; decide +kernel

theorem obs_B_39_1 : (walksAux (E 39) 0).all (fun w => w.length == 1 + 1 && w.all (· < 39)) = true := by
  decide +kernel

theorem miss_39_1 : ∀ w, w ∈ (walksAux (E 39) 0).filter
    (fun w => !(maskOf 39 (winsR 39 1)).testBit (encR 39 w)) ↔ w ∈ ([[5, 3], [11, 6], [11, 26], [14, 23], [17, 15], [23, 21], [29, 30], [32, 32], [35, 11], [35, 26], [35, 29], [35, 35], [38, 35]] : List (List Nat)) := by
  rw [obs_mask_39_1]; exact mem_iff_of_all _ _ (by decide +kernel) (by decide +kernel)

/-- Row (m, k) = (39, 1) (proved-lean): within the first 2,866 states exactly 292 walks of the
bound occur as windows, and the walks of the bound that do not are exactly the ones listed. -/
theorem observed_39_1 : (∀ w, (∃ j, 1 ≤ j ∧ j + 1 ≤ 2866 ∧ win 39 (c j) 1 = w) ↔ w ∈ obsL_39_1) ∧
    obsL_39_1.length = 292 ∧ obsL_39_1.Nodup ∧
    ∀ w, (w ∈ walksAux (E 39) 0 ∧ ¬ (∃ j, 1 ≤ j ∧ j + 1 ≤ 2866 ∧ win 39 (c j) 1 = w)) ↔ w ∈ ([[5, 3], [11, 6], [11, 26], [14, 23], [17, 15], [23, 21], [29, 30], [32, 32], [35, 11], [35, 26], [35, 29], [35, 35], [38, 35]] : List (List Nat)) := by
  have hiff := obs_row 39 1 (by decide) (by decide) _ (fun j hj => window_mem (by decide) 0 j hj) obs_B_39_1
  refine ⟨fun w => obs_eq_39_1 ▸ hiff w, by decide +kernel,
    obs_eq_39_1 ▸ obsList_nodup _ _ _ (walksAux_nodup E39_size.2 0), missing_sound 39 _ _ _ hiff _ miss_39_1⟩

theorem obs_mask_45_1 : maskOf 45 (winsR 45 1) = obsmask_45_1 := by decide +kernel

theorem obs_eq_45_1 : obsList 45 (winsR 45 1) (walksAux (E 45) 0) = obsL_45_1 := by
  unfold obsList; rw [obs_mask_45_1]; decide +kernel

theorem obs_B_45_1 : (walksAux (E 45) 0).all (fun w => w.length == 1 + 1 && w.all (· < 45)) = true := by
  decide +kernel

theorem miss_45_1 : ∀ w, w ∈ (walksAux (E 45) 0).filter
    (fun w => !(maskOf 45 (winsR 45 1)).testBit (encR 45 w)) ↔ w ∈ ([[2, 5], [2, 23], [2, 35], [8, 0], [8, 8], [8, 29], [11, 9], [14, 17], [17, 3], [17, 17], [17, 20], [23, 11], [26, 12], [29, 15], [32, 29], [38, 36]] : List (List Nat)) := by
  rw [obs_mask_45_1]; exact mem_iff_of_all _ _ (by decide +kernel) (by decide +kernel)

/-- Row (m, k) = (45, 1) (proved-lean): within the first 2,866 states exactly 290 walks of the
bound occur as windows, and the walks of the bound that do not are exactly the ones listed. -/
theorem observed_45_1 : (∀ w, (∃ j, 1 ≤ j ∧ j + 1 ≤ 2866 ∧ win 45 (c j) 1 = w) ↔ w ∈ obsL_45_1) ∧
    obsL_45_1.length = 290 ∧ obsL_45_1.Nodup ∧
    ∀ w, (w ∈ walksAux (E 45) 0 ∧ ¬ (∃ j, 1 ≤ j ∧ j + 1 ≤ 2866 ∧ win 45 (c j) 1 = w)) ↔ w ∈ ([[2, 5], [2, 23], [2, 35], [8, 0], [8, 8], [8, 29], [11, 9], [14, 17], [17, 3], [17, 17], [17, 20], [23, 11], [26, 12], [29, 15], [32, 29], [38, 36]] : List (List Nat)) := by
  have hiff := obs_row 45 1 (by decide) (by decide) _ (fun j hj => window_mem (by decide) 0 j hj) obs_B_45_1
  refine ⟨fun w => obs_eq_45_1 ▸ hiff w, by decide +kernel,
    obs_eq_45_1 ▸ obsList_nodup _ _ _ (walksAux_nodup E45_size.2 0), missing_sound 45 _ _ _ hiff _ miss_45_1⟩

end RowlandMod15
