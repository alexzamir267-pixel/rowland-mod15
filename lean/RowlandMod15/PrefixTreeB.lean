import RowlandMod15.PrefixTerms
/-
T-0014: kernel check of the Lucas certificates in subtrees 8 to 15 (depth 4).
Kept in its own module so that each Lean process stays near 2 GB.
-/
namespace RowlandMod15

theorem tree_part_8 : treeOK certTree ((subtrees 4 certTree).getD 8 .leaf) = true := by
  decide +kernel
theorem tree_part_9 : treeOK certTree ((subtrees 4 certTree).getD 9 .leaf) = true := by
  decide +kernel
theorem tree_part_10 : treeOK certTree ((subtrees 4 certTree).getD 10 .leaf) = true := by
  decide +kernel
theorem tree_part_11 : treeOK certTree ((subtrees 4 certTree).getD 11 .leaf) = true := by
  decide +kernel
theorem tree_part_12 : treeOK certTree ((subtrees 4 certTree).getD 12 .leaf) = true := by
  decide +kernel
theorem tree_part_13 : treeOK certTree ((subtrees 4 certTree).getD 13 .leaf) = true := by
  decide +kernel
theorem tree_part_14 : treeOK certTree ((subtrees 4 certTree).getD 14 .leaf) = true := by
  decide +kernel
theorem tree_part_15 : treeOK certTree ((subtrees 4 certTree).getD 15 .leaf) = true := by
  decide +kernel

end RowlandMod15
