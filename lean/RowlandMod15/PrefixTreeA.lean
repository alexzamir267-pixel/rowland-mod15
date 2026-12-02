import RowlandMod15.PrefixTerms
/-
T-0014: kernel check of the 15 Lucas certificates above depth 4 and of subtrees 0 to 7.
Kept in its own module so that each Lean process stays near 2 GB.
-/
namespace RowlandMod15

theorem tree_top : treeOKTop certTree 4 certTree = true := by decide +kernel

theorem tree_part_0 : treeOK certTree ((subtrees 4 certTree).getD 0 .leaf) = true := by
  decide +kernel
theorem tree_part_1 : treeOK certTree ((subtrees 4 certTree).getD 1 .leaf) = true := by
  decide +kernel
theorem tree_part_2 : treeOK certTree ((subtrees 4 certTree).getD 2 .leaf) = true := by
  decide +kernel
theorem tree_part_3 : treeOK certTree ((subtrees 4 certTree).getD 3 .leaf) = true := by
  decide +kernel
theorem tree_part_4 : treeOK certTree ((subtrees 4 certTree).getD 4 .leaf) = true := by
  decide +kernel
theorem tree_part_5 : treeOK certTree ((subtrees 4 certTree).getD 5 .leaf) = true := by
  decide +kernel
theorem tree_part_6 : treeOK certTree ((subtrees 4 certTree).getD 6 .leaf) = true := by
  decide +kernel
theorem tree_part_7 : treeOK certTree ((subtrees 4 certTree).getD 7 .leaf) = true := by
  decide +kernel

end RowlandMod15
