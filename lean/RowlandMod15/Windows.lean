import RowlandMod15.General
/-
T-0015, part 1: windows of a residue list and a Boolean checker for "every walk occurs, and the
last one first occurs at a given place".

`wins k R` lists the windows of k + 1 consecutive entries of R in order. If entry i of R is
c (i + 1) mod m, window i is `win m (c (i + 1)) k` (`wins_eq_win`). `coverOK V n W ws` checks
that each walk of W occurs as one of the first n windows (at the index given in `ws`) and that
window n - 1 does not occur among the windows before it (`cover_sound`). Nothing about how the
witnesses were found is trusted: the kernel re-checks them.
-/
namespace RowlandMod15

/-- All windows of k + 1 consecutive entries of R, in order. (Testing the length of the
window, not of R, keeps the kernel's work linear in the length of R.) -/
def wins (k : Nat) : List Nat → List (List Nat)
  | [] => []
  | a :: R => if ((a :: R).take (k + 1)).length = k + 1 then (a :: R).take (k + 1) :: wins k R
      else []

theorem wins_get (k : Nat) : ∀ (R : List Nat) (i : Nat), i + k < R.length →
    (wins k R)[i]? = some ((R.drop i).take (k + 1)) := by
  intro R
  induction R with
  | nil => intro i h; simp at h
  | cons a R ih =>
    intro i h
    have hl : ((a :: R).take (k + 1)).length = k + 1 := by
      rw [List.length_take]; omega
    cases i with
    | zero => simp only [wins, if_pos hl]; rfl
    | succ i =>
      simp only [List.length_cons] at h
      rw [wins, if_pos hl]
      simp only [List.getElem?_cons_succ, List.drop_succ_cons]
      exact ih i (by omega)

theorem getElem_of_getElem? {R : List Nat} {i v : Nat} (h : i < R.length)
    (hv : R[i]? = some v) : R[i] = v := by
  rw [List.getElem?_eq_getElem h] at hv
  exact Option.some.inj hv

/-- If entry i of R is c (i + 1) mod m, the window of k + 1 entries at i is `win m (c (i + 1)) k`. -/
theorem take_drop_win (m : Nat) (R : List Nat)
    (hR : ∀ i, i < R.length → R[i]? = some (c (i + 1) % m)) :
    ∀ k i, i + k < R.length → (R.drop i).take (k + 1) = win m (c (i + 1)) k := by
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [List.drop_eq_getElem_cons (by omega), getElem_of_getElem? (by omega) (hR i (by omega))]
    rfl
  | succ k ih =>
    intro i hi
    rw [List.drop_eq_getElem_cons (by omega), getElem_of_getElem? (by omega) (hR i (by omega)),
      List.take_succ_cons, ih (i + 1) (by omega), win_c m (i + 1) k (by omega)]

theorem wins_eq_win (m k : Nat) (R : List Nat)
    (hR : ∀ i, i < R.length → R[i]? = some (c (i + 1) % m)) (i : Nat) (hi : i + k < R.length) :
    (wins k R)[i]? = some (win m (c (i + 1)) k) := by
  rw [wins_get k R i hi, take_drop_win m R hR k i hi]

/-- Each walk w of W, paired with a claimed index i < n, is window i of V. -/
def witOK (V : List (List Nat)) (n : Nat) : List (List Nat) → List Nat → Bool
  | [], _ => true
  | w :: W, i :: is => decide (i < n) && decide (V[i]? = some w) && witOK V n W is
  | _ :: _, [] => false

theorem witOK_sound (V : List (List Nat)) (n : Nat) : ∀ W ws, witOK V n W ws = true →
    ∀ w ∈ W, ∃ i, i < n ∧ V[i]? = some w := by
  intro W
  induction W with
  | nil => intro _ _ w hw; simp at hw
  | cons u W ih =>
    intro ws h w hw
    cases ws with
    | nil => simp [witOK] at h
    | cons i is =>
      simp only [witOK, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.mp hw with h1 | h1
      · subst h1; exact ⟨i, h.1.1, h.1.2⟩
      · exact ih is h.2 w h1

/-- Witnesses for W among the first n windows, and window n - 1 is new at n - 1. -/
def coverOK (V : List (List Nat)) (n : Nat) (W : List (List Nat)) (ws : List Nat) : Bool :=
  witOK V n W ws && match V[n - 1]? with
    | some w => !((V.take (n - 1)).contains w)
    | none => false

/-- Every walk of W occurs as the mod m window of states j, ..., j + k for some j with
j + k <= N, that is, by state N. -/
def Covered (m k N : Nat) (W : List (List Nat)) : Prop :=
  ∀ w ∈ W, ∃ j, 1 ≤ j ∧ j + k ≤ N ∧ win m (c j) k = w

theorem cover_sound (m k n : Nat) (hn : 1 ≤ n) (V : List (List Nat))
    (hV : ∀ i, i < n → V[i]? = some (win m (c (i + 1)) k))
    (W : List (List Nat)) (ws : List Nat) (h : coverOK V n W ws = true) :
    Covered m k (n + k) W ∧ ∀ j, 1 ≤ j → j < n → win m (c j) k ≠ win m (c n) k := by
  simp only [coverOK, Bool.and_eq_true] at h
  obtain ⟨hw, hmin⟩ := h
  refine ⟨fun w hwW => ?_, fun j hj hjn heq => ?_⟩
  · obtain ⟨i, hi, hVi⟩ := witOK_sound V n W ws hw w hwW
    refine ⟨i + 1, by omega, by omega, ?_⟩
    rw [hV i hi] at hVi
    exact Option.some.inj hVi
  · have hlast := hV (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega] at hlast
    rw [hlast] at hmin
    dsimp only at hmin
    have hj' := hV (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega, heq] at hj'
    have hmem : win m (c n) k ∈ V.take (n - 1) := by
      rw [List.mem_iff_getElem?]
      exact ⟨j - 1, by rw [List.getElem?_take_of_lt (by omega)]; exact hj'⟩
    rw [← List.contains_iff_mem] at hmem
    rw [hmem] at hmin
    exact absurd hmin (by decide)

/-- A row is closed at state N: T_k(m) = W, every walk of W occurs by state N, and N is least. -/
theorem row_closed (m k n : Nat) (hn : 1 ≤ n) (V : List (List Nat))
    (hV : ∀ i, i < n → V[i]? = some (win m (c (i + 1)) k))
    (W : List (List Nat)) (hup : ∀ j, 1 ≤ j → win m (c j) k ∈ W) (ws : List Nat)
    (h : coverOK V n W ws = true) :
    (∀ w, (∃ j, 1 ≤ j ∧ win m (c j) k = w) ↔ w ∈ W) ∧
      Covered m k (n + k) W ∧ ¬ Covered m k (n + k - 1) W := by
  obtain ⟨hcov, hmin⟩ := cover_sound m k n hn V hV W ws h
  refine ⟨fun w => ⟨?_, fun hw => ?_⟩, hcov, fun hc => ?_⟩
  · rintro ⟨j, hj, rfl⟩; exact hup j hj
  · obtain ⟨j, hj, _, hjw⟩ := hcov w hw; exact ⟨j, hj, hjw⟩
  · obtain ⟨j, hj, hjN, hjw⟩ := hc _ (hup n hn)
    exact hmin j hj (by omega) hjw

end RowlandMod15
