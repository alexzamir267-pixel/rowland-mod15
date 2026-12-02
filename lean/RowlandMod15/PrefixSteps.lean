import RowlandMod15.PrefixTerms
/-
T-0014: kernel check of the 2,865 step certificates (three segments) and of the 157 window witnesses.
Kept in its own module so that each Lean process stays near 2 GB.
-/
namespace RowlandMod15

noncomputable def prefixResidues : List Nat := (states 5 prefixSteps).map (· % 15)

theorem steps_seg_0 : stepsOK certTree 5 (seg prefixSteps 0) = true := by decide +kernel
theorem steps_seg_1 :
    stepsOK certTree (lastState 5 (seg prefixSteps 0)) (seg prefixSteps 1) = true := by
  decide +kernel
theorem steps_seg_2 : stepsOK certTree (lastState (lastState 5 (seg prefixSteps 0))
    (seg prefixSteps 1)) (seg prefixSteps 2) = true := by
  decide +kernel

theorem steps_length : prefixSteps.length = 2865 := by decide +kernel

theorem residues_length : prefixResidues.length = 2866 := by decide +kernel

theorem windows_ok : witnessOK prefixResidues 2866 W2 w2Witness = true := by decide +kernel

end RowlandMod15
