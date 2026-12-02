import RowlandMod15.Mod15
import RowlandMod15.PrefixTreeA
import RowlandMod15.PrefixTreeB
import RowlandMod15.PrefixSteps
/-
T-0014, part 3: the lower bound of Theorem 5, proved-lean.

The kernel checks all 3,596 Lucas certificates and all 2,865 step certificates of
`certificate.json` (`tree_ok`, `steps_ok`), so the first 2,866 states of the orbit are the states
replayed from the certificate (`prefix_states`), and every triple of W2 occurs as a mod 15
window c k, c (k+1), c (k+2) with 1 <= k <= 2864 (`theorem5_lower`). With
`theorem5_upper` this gives Theorem 5 in full (`theorem5`).
-/
namespace RowlandMod15

noncomputable section

theorem subtrees_length : (subtrees 4 certTree).length = 16 := by decide +kernel

theorem tree_ok : treeOK certTree certTree = true := by
  refine treeOK_of_parts certTree 4 certTree tree_top (fun u hu => ?_)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  rw [getD_of_mem _ CTree.leaf i hi]
  rw [subtrees_length] at hi
  match i, hi with
  | 0, _ => exact tree_part_0
  | 1, _ => exact tree_part_1
  | 2, _ => exact tree_part_2
  | 3, _ => exact tree_part_3
  | 4, _ => exact tree_part_4
  | 5, _ => exact tree_part_5
  | 6, _ => exact tree_part_6
  | 7, _ => exact tree_part_7
  | 8, _ => exact tree_part_8
  | 9, _ => exact tree_part_9
  | 10, _ => exact tree_part_10
  | 11, _ => exact tree_part_11
  | 12, _ => exact tree_part_12
  | 13, _ => exact tree_part_13
  | 14, _ => exact tree_part_14
  | 15, _ => exact tree_part_15
  | _ + 16, h => omega

theorem steps_ok : stepsOK certTree 5 prefixSteps = true :=
  stepsOK_of_segs certTree prefixSteps (by rw [steps_length]; decide)
    steps_seg_0 steps_seg_1 steps_seg_2

theorem prefix_parts : treeOK certTree certTree = true ∧ stepsOK certTree 5 prefixSteps = true ∧
    prefixSteps.length = 2865 ∧ ∀ t ∈ W2, ∃ i, i + 2 < prefixResidues.length ∧
      t = (prefixResidues.getD i 0, prefixResidues.getD (i + 1) 0,
        prefixResidues.getD (i + 2) 0) :=
  ⟨tree_ok, steps_ok, steps_length,
    witnessOK_sound prefixResidues residues_length W2 w2Witness windows_ok⟩

/-- The certified states agree with the orbit: entry i is c (i + 1), for i <= 2865. -/
theorem prefix_states (i : Nat) (hi : i ≤ 2865) :
    (states 5 prefixSteps).getD i 0 = c (i + 1) := by
  obtain ⟨h1, h2, h3, _⟩ := prefix_parts
  rw [states_eq certTree h1 prefixSteps 5 0 rfl h2 i (by omega), Nat.zero_add]
  rfl

theorem getD_map_mod (l : List Nat) (m i : Nat) : (l.map (· % m)).getD i 0 = l.getD i 0 % m := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih => cases i with
    | zero => simp
    | succ i => simp only [List.map_cons, List.getD_cons_succ]; exact ih i

/-- Lower bound of Theorem 5 (proved-lean): every triple of W2 occurs among the mod 15
windows of the first 2,866 states. -/
theorem theorem5_lower : ∀ t ∈ W2, ∃ k, 1 ≤ k ∧ k ≤ 2864 ∧
    (c k % 15, c (k + 1) % 15, c (k + 2) % 15) = t := by
  intro t ht
  obtain ⟨_, _, h3, h4⟩ := prefix_parts
  obtain ⟨i, hi, hti⟩ := h4 t ht
  rw [residues_length] at hi
  refine ⟨i + 1, by omega, by omega, ?_⟩
  simp only [prefixResidues, getD_map_mod] at hti
  rw [prefix_states i (by omega), prefix_states (i + 1) (by omega),
    prefix_states (i + 2) (by omega)] at hti
  exact hti.symm

/-- Theorem 5 (proved-lean): the set of mod 15 windows of three consecutive states is
exactly W2 (157 triples), and every triple already occurs by state 2,866. -/
theorem theorem5 (t : Nat × Nat × Nat) :
    (∃ k, 1 ≤ k ∧ (c k % 15, c (k + 1) % 15, c (k + 2) % 15) = t) ↔ t ∈ W2 := by
  constructor
  · rintro ⟨k, hk, rfl⟩; exact theorem5_upper k hk
  · intro ht
    obtain ⟨k, hk, _, h⟩ := theorem5_lower t ht
    exact ⟨k, hk, h⟩

end

end RowlandMod15
