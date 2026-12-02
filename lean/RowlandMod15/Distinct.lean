import RowlandMod15.Sharpen
/-
T-0012: the two counting gaps left by T-0010 and T-0011, closed in the kernel cheaply.

1. |E(105)| = 1,198 with no repeated pair. `E_nodup` reduces distinctness of E(m) to
   distinctness of each successor list `succs m r` (the pairs of E(m) with first entry r).
   The kernel then checks 105 short lists instead of one list of 1,198 pairs.
2. P_2(m) for m = 5, 7, 11, 13. `dedupBy` builds a duplicate-free list with exactly the
   members of a given list in one pass, keeping each numeric code once. Soundness needs
   only that decoding inverts encoding on the given list, which the kernel checks, so any
   coding works.
-/
namespace RowlandMod15

/-! ### Distinctness of E(m) from distinctness of each successor list -/

theorem E_nodup {m : Nat} (h : ∀ r, r < m → (succs m r).Nodup) : (E m).Nodup := by
  unfold E List.Nodup
  rw [List.pairwise_flatMap]
  constructor
  · intro r hr
    rw [List.pairwise_map]
    exact (h r (List.mem_range.mp hr)).imp fun hne e => hne (congrArg Prod.snd e)
  · refine List.pairwise_lt_range.imp ?_
    intro a b hab x hx y hy e
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hy
    have := congrArg Prod.fst e
    simp only at this
    omega

/-- Kernel check: each of the 105 successor lists of E(105) has no repeated entry. -/
theorem succs105_nodupB : ((List.range 105).all fun r => nodupB (succs 105 r)) = true := by
  decide +kernel

/-- Theorem 4 of the paper, fully proved-lean: E(105) has exactly 1,198 distinct pairs. -/
theorem E105_size : (E 105).length = 1198 ∧ (E 105).Nodup := by
  refine ⟨E105_length, E_nodup fun r hr => nodupB_spec _ ?_⟩
  exact List.all_eq_true.mp succs105_nodupB r (List.mem_range.mpr hr)

/-! ### Duplicate-free enumeration through a code -/

/-- Add a code to an accumulator unless it is already there. -/
def addCode (l : List Nat) (x : Nat) : List Nat := if l.contains x then l else x :: l

/-- The distinct codes of the elements of L, collected in one pass over L. -/
def codes {α : Type} (enc : α → Nat) (L : List α) : List Nat :=
  L.foldl (fun acc w => addCode acc (enc w)) []

/-- The decoded distinct codes: a duplicate-free list with the members of L (`dedupBy_spec`). -/
def dedupBy {α : Type} (enc : α → Nat) (dec : Nat → α) (L : List α) : List α :=
  (codes enc L).map dec

theorem foldl_addCode {α : Type} (enc : α → Nat) :
    ∀ (L : List α) (acc : List Nat), acc.Nodup →
      (L.foldl (fun acc w => addCode acc (enc w)) acc).Nodup ∧
      ∀ x, x ∈ L.foldl (fun acc w => addCode acc (enc w)) acc ↔ x ∈ acc ∨ ∃ w ∈ L, enc w = x := by
  intro L
  induction L with
  | nil => intro acc h; simp [h]
  | cons w L ih =>
    intro acc h
    have hstep : (addCode acc (enc w)).Nodup ∧
        ∀ x, x ∈ addCode acc (enc w) ↔ x ∈ acc ∨ enc w = x := by
      unfold addCode
      by_cases hc : acc.contains (enc w) = true
      · rw [if_pos hc]
        refine ⟨h, fun x => ⟨Or.inl, ?_⟩⟩
        rintro (hx | rfl)
        · exact hx
        · exact List.contains_iff_mem.mp hc
      · rw [if_neg hc]
        refine ⟨List.nodup_cons.mpr ⟨fun hm => hc (List.contains_iff_mem.mpr hm), h⟩, ?_⟩
        intro x
        rw [List.mem_cons]
        constructor
        · rintro (rfl | hx)
          · exact Or.inr rfl
          · exact Or.inl hx
        · rintro (hx | rfl)
          · exact Or.inr hx
          · exact Or.inl rfl
    obtain ⟨hn, hm⟩ := ih _ hstep.1
    refine ⟨hn, fun x => ?_⟩
    rw [List.foldl_cons, hm, hstep.2]
    constructor
    · rintro ((hx | hx) | ⟨v, hv, hvx⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨w, List.mem_cons_self, hx⟩
      · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, hvx⟩
    · rintro (hx | ⟨v, hv, hvx⟩)
      · exact Or.inl (Or.inl hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact Or.inl (Or.inr hvx)
        · exact Or.inr ⟨v, hv, hvx⟩

theorem codes_spec {α : Type} (enc : α → Nat) (L : List α) :
    (codes enc L).Nodup ∧ ∀ x, x ∈ codes enc L ↔ ∃ w ∈ L, enc w = x := by
  obtain ⟨hn, hm⟩ := foldl_addCode enc L [] List.nodup_nil
  exact ⟨hn, fun x => by rw [codes, hm]; simp⟩

theorem dedupBy_spec {α : Type} [BEq α] [LawfulBEq α] (enc : α → Nat) (dec : Nat → α)
    (L : List α) (h : L.all (fun w => dec (enc w) == w) = true) :
    (dedupBy enc dec L).Nodup ∧ ∀ x, x ∈ dedupBy enc dec L ↔ x ∈ L := by
  have hw : ∀ w ∈ L, dec (enc w) = w := fun w hw => beq_iff_eq.mp (List.all_eq_true.mp h w hw)
  obtain ⟨hn, hm⟩ := codes_spec enc L
  refine ⟨?_, ?_⟩
  · unfold dedupBy List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hn
    intro a b ha hb hab e
    obtain ⟨w1, hw1, rfl⟩ := (hm a).mp ha
    obtain ⟨w2, hw2, rfl⟩ := (hm b).mp hb
    rw [hw w1 hw1, hw w2 hw2] at e
    exact hab (by rw [e])
  · intro x
    unfold dedupBy
    rw [List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨w, hwL, rfl⟩ := (hm a).mp ha
      rw [hw w hwL]; exact hwL
    · intro hx
      exact ⟨enc x, (hm _).mpr ⟨x, hx, rfl⟩, hw x hx⟩

/-- Base-m code of a walk and its inverse for walks of three residues. -/
def enc3 (m : Nat) (w : List Nat) : Nat := w.foldl (fun acc x => acc * m + x) 0
def dec3 (m x : Nat) : List Nat := [x / (m * m), x / m % m, x % m]

/-- The duplicate-free form of `Praw m 1` (two-edge walks of E(3m) reduced mod m). -/
def P2 (m : Nat) : List (List Nat) := dedupBy (enc3 m) (dec3 m) (Praw m 1)

theorem P2_spec (m : Nat) (h : (Praw m 1).all (fun w => dec3 m (enc3 m w) == w) = true) :
    (P2 m).Nodup ∧ ∀ x, x ∈ P2 m ↔ x ∈ Praw m 1 :=
  dedupBy_spec _ _ _ h

/-! ### The sharpened bounds of T-0003 as distinct counts (proved-lean) -/

/-- (7, 2) row: the windows of three states mod 7 lie in a set of exactly 214 triples. -/
theorem P2_7_size : (P2 7).length = 214 ∧ (P2 7).Nodup ∧ ∀ x, x ∈ P2 7 ↔ x ∈ Praw 7 1 :=
  ⟨by decide +kernel, P2_spec 7 (by decide +kernel)⟩

/-- (5, 2) row: 63 triples, the bound of Theorem 7 by the projection argument. -/
theorem P2_5_size : (P2 5).length = 63 ∧ (P2 5).Nodup ∧ ∀ x, x ∈ P2 5 ↔ x ∈ Praw 5 1 :=
  ⟨by decide +kernel, P2_spec 5 (by decide +kernel)⟩

/-- Upper bound of the (7, 2) row with its size (proved-lean): every mod 7 window of three
consecutive states lies in P2 7, a duplicate-free list of 214 triples. -/
theorem row_7_2 (j : Nat) (hj : 1 ≤ j) : win 7 (c j) 2 ∈ P2 7 :=
  (P2_7_size.2.2 _).mpr (row_7_2_upper j hj)

end RowlandMod15
