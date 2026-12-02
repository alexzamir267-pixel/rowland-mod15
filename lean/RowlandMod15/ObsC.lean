import RowlandMod15.ObsBase
/-
T-0016, open rows (105, 1): observed windows within the certified prefix (proved-lean).
See `ObsBase.lean`.
-/
namespace RowlandMod15

theorem obs_mask_105_1 : maskOf 105 (winsR 105 1) = obsmask_105_1 := by decide +kernel

theorem obs_eq_105_1 : obsList 105 (winsR 105 1) (walksAux (E 105) 0) = obsL_105_1 := by
  unfold obsList; rw [obs_mask_105_1]; decide +kernel

theorem obs_B_105_1 : (walksAux (E 105) 0).all (fun w => w.length == 1 + 1 && w.all (· < 105)) = true := by
  decide +kernel

/-- Row (m, k) = (105, 1) (proved-lean): within the first 2,866 states exactly 688 walks of the
bound occur as windows. -/
theorem observed_105_1 : (∀ w, (∃ j, 1 ≤ j ∧ j + 1 ≤ 2866 ∧ win 105 (c j) 1 = w) ↔ w ∈ obsL_105_1) ∧
    obsL_105_1.length = 688 ∧ obsL_105_1.Nodup := by
  have hiff := obs_row 105 1 (by decide) (by decide) _ (fun j hj => window_mem (by decide) 0 j hj) obs_B_105_1
  exact ⟨fun w => obs_eq_105_1 ▸ hiff w, by decide +kernel,
    obs_eq_105_1 ▸ obsList_nodup _ _ _ (walksAux_nodup E105_size.2 0)⟩

end RowlandMod15
