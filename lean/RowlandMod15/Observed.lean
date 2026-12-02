import RowlandMod15.Windows
/-
T-0016, part 1: the set of windows observed in a list of windows, as a bit mask.

`encR m` reads a list as base-m digits (least significant first); on lists of equal length
with entries below m it is injective (`encR_inj`). `maskOf m V` sets bit `encR m v` for each
window v of V, and a bit is set exactly when some window has that code (`maskOf_testBit`).
`obsList m V B` keeps the walks of the bound B whose bit is set. If every window lies in B
and the walks of B have k + 1 entries below m, a walk is observed exactly when it lies in
`obsList` (`observed_iff`). The kernel only evaluates one fold over the windows and one bit
test per walk of B. (A first version checked one witness index per observed walk instead;
for the 688 edges mod 105 that needed more than 6 GB.)
-/
namespace RowlandMod15

def encR (m : Nat) : List Nat → Nat
  | [] => 0
  | a :: l => a + m * encR m l

theorem encR_inj (m : Nat) : ∀ v w : List Nat, v.length = w.length → (∀ x ∈ v, x < m) →
    (∀ x ∈ w, x < m) → encR m v = encR m w → v = w := by
  intro v
  induction v with
  | nil => intro w hl _ _ _; cases w with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons a v ih =>
    intro w hl hv hw he
    cases w with
    | nil => simp at hl
    | cons b w =>
      have ha : a < m := hv a (by simp)
      have hb : b < m := hw b (by simp)
      simp only [encR] at he
      have h1 : a = b := by
        have := congrArg (· % m) he
        simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
        exact this
      have h2 : encR m v = encR m w := by
        have := congrArg (· / m) he
        simp only [Nat.add_mul_div_left _ _ (by omega : 0 < m), Nat.div_eq_of_lt ha,
          Nat.div_eq_of_lt hb, Nat.zero_add] at this
        exact this
      rw [h1, ih w (by simpa using hl) (fun x hx => hv x (by simp [hx]))
        (fun x hx => hw x (by simp [hx])) h2]

def maskOf (m : Nat) (V : List (List Nat)) : Nat :=
  V.foldl (fun acc v => acc ||| (1 <<< encR m v)) 0

def obsList (m : Nat) (V B : List (List Nat)) : List (List Nat) :=
  B.filter fun w => (maskOf m V).testBit (encR m w)

theorem foldl_mask (m x : Nat) : ∀ (V : List (List Nat)) (acc : Nat),
    (V.foldl (fun acc v => acc ||| (1 <<< encR m v)) acc).testBit x = true ↔
      (acc.testBit x = true ∨ ∃ v ∈ V, encR m v = x) := by
  intro V
  induction V with
  | nil => intro acc; simp
  | cons u V ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ((h | h) | ⟨v, hv, hvx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨u, List.mem_cons_self, h⟩
      · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, hvx⟩
    · rintro (h | ⟨v, hv, hvx⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hv with h1 | h1
        · subst h1; exact Or.inl (Or.inr hvx)
        · exact Or.inr ⟨v, h1, hvx⟩

theorem maskOf_testBit (m x : Nat) (V : List (List Nat)) :
    (maskOf m V).testBit x = true ↔ ∃ v ∈ V, encR m v = x := by
  unfold maskOf
  rw [foldl_mask]
  simp [Nat.zero_testBit]

theorem mem_wins (k : Nat) : ∀ (R : List Nat) (v : List Nat), v ∈ wins k R →
    ∃ i, i + k < R.length ∧ (R.drop i).take (k + 1) = v := by
  intro R
  induction R with
  | nil => intro v hv; simp [wins] at hv
  | cons a R ih =>
    intro v hv
    unfold wins at hv
    split at hv
    · next hl =>
      rcases List.mem_cons.mp hv with h1 | h1
      · refine ⟨0, ?_, h1.symm⟩
        rw [List.length_take] at hl
        simp only [List.length_cons] at hl ⊢
        omega
      · obtain ⟨i, hi, hiv⟩ := ih v h1
        exact ⟨i + 1, by simp; omega, by simpa using hiv⟩
    · simp at hv

theorem win_props (m : Nat) (hm : 1 ≤ m) :
    ∀ k n, (win m n k).length = k + 1 ∧ ∀ x ∈ win m n k, x < m := by
  intro k
  induction k with
  | zero => intro n; simp [win]; exact Nat.mod_lt _ (by omega)
  | succ k ih =>
    intro n
    obtain ⟨h1, h2⟩ := ih (step n)
    refine ⟨by simp [win, h1], fun x hx => ?_⟩
    simp only [win, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.mod_lt _ (by omega)
    · exact h2 x hx

/-- A walk is a window of states j, ..., j + k inside R (j + k <= R.length) exactly when it
lies in `obsList`, given the upper bound B and that its walks have k + 1 entries below m. -/
theorem observed_iff (m k : Nat) (hm : 1 ≤ m) (R : List Nat)
    (hR : ∀ i, i < R.length → R[i]? = some (c (i + 1) % m))
    (B : List (List Nat)) (hup : ∀ j, 1 ≤ j → win m (c j) k ∈ B)
    (hB : B.all (fun w => w.length == k + 1 && w.all (· < m)) = true) (w : List Nat) :
    (∃ j, 1 ≤ j ∧ j + k ≤ R.length ∧ win m (c j) k = w) ↔ w ∈ obsList m (wins k R) B := by
  constructor
  · rintro ⟨j, hj, hjn, rfl⟩
    have hVj := wins_eq_win m k R hR (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at hVj
    have hmem : win m (c j) k ∈ wins k R := List.mem_iff_getElem?.mpr ⟨j - 1, hVj⟩
    unfold obsList
    rw [List.mem_filter, maskOf_testBit]
    exact ⟨hup j hj, _, hmem, rfl⟩
  · intro hw
    unfold obsList at hw
    rw [List.mem_filter, maskOf_testBit] at hw
    obtain ⟨hwB, v, hv, hvw⟩ := hw
    obtain ⟨i, hi, hiv⟩ := mem_wins k R v hv
    rw [take_drop_win m R hR k i hi] at hiv
    subst hiv
    have hwp := List.all_eq_true.mp hB w hwB
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hwp
    obtain ⟨hl, hlt⟩ := win_props m hm k (c (i + 1))
    exact ⟨i + 1, by omega, by omega, encR_inj m _ _ (by rw [hl, hwp.1]) hlt hwp.2 hvw⟩

/-- The missing walks of B are exactly the walks of L, if L is the set of walks of B whose
bit is clear. The conclusion includes L ⊆ B (strengthened in T-0018). -/
theorem missing_sound (m : Nat) (V B : List (List Nat)) (Obs : List Nat → Prop)
    (hiff : ∀ w, Obs w ↔ w ∈ obsList m V B) (L : List (List Nat))
    (hL : ∀ w, w ∈ B.filter (fun w => !(maskOf m V).testBit (encR m w)) ↔ w ∈ L) :
    ∀ w, (w ∈ B ∧ ¬ Obs w) ↔ w ∈ L := by
  intro w
  rw [← hL, List.mem_filter, hiff]
  unfold obsList
  rw [List.mem_filter]
  cases (maskOf m V).testBit (encR m w) <;> simp

theorem mem_iff_of_all (F L : List (List Nat)) (h1 : F.all (fun w => L.contains w) = true)
    (h2 : L.all (fun w => F.contains w) = true) : ∀ w, w ∈ F ↔ w ∈ L := by
  intro w
  rw [List.all_eq_true] at h1 h2
  exact ⟨fun h => List.contains_iff_mem.mp (h1 w h), fun h => List.contains_iff_mem.mp (h2 w h)⟩

theorem obsList_nodup (m : Nat) (V B : List (List Nat)) (hB : B.Nodup) : (obsList m V B).Nodup :=
  List.Nodup.sublist List.filter_sublist hB

end RowlandMod15
