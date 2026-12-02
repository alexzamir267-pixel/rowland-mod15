import RowlandMod15.ObsData
import RowlandMod15.CoverBridge
import RowlandMod15.Walks
import RowlandMod15.Distinct
/-
T-0016: the observed windows of the open rows, proved-lean.

`winsR m k` lists the mod m windows of k + 1 consecutive states within the certified
2,866-state prefix (`wins_resL`). For each open row, `observed_m_k` states that a walk is a
window c j, ..., c (j + k) mod m with j + k <= 2866 exactly when it lies in
`obsList m (winsR m k) B`, a duplicate-free list of the listed size; for the rows with few
missing walks it also lists them. The kernel evaluates one fold over the windows (the bit mask)
and one bit test per walk of B (`observed_iff`, `missing_sound` in `Observed.lean`).
-/
namespace RowlandMod15

noncomputable def winsR (m k : Nat) : List (List Nat) := wins k (resL.map (· % m))

theorem obs_row (m k : Nat) (hm : 1 ≤ m) (hd : m ∣ 135135) (B : List (List Nat))
    (hup : ∀ j, 1 ≤ j → win m (c j) k ∈ B)
    (hB : B.all (fun w => w.length == k + 1 && w.all (· < m)) = true) (w : List Nat) :
    (∃ j, 1 ≤ j ∧ j + k ≤ 2866 ∧ win m (c j) k = w) ↔ w ∈ obsList m (winsR m k) B := by
  have := observed_iff m k hm (resL.map (· % m)) (resL_mod m hd) B hup hB w
  rwa [List.length_map, resL_length] at this

end RowlandMod15
