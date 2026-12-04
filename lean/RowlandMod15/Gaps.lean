import RowlandMod15.Distinct
/-
T-0018: close the statement gaps found in the T-0017 review (`reviews/T-0017.md`).

1. `P2_5_eq_T25`: the projected bound P_2(5) and the set T25 of Theorem 7 have the same members.
2. `W2_5_diff_T25`: W_2(5) has no repeated walk, and W_2(5) minus T25 is exactly
   {(0, 4, 0), (0, 4, 2), (0, 4, 4)}.
3. `not_mem_W2_5_043`: (0, 4, 3) is not a walk of E(5).
4. `walks_proj`: if every edge of E(M) reduces mod m to an edge of E(m), then every walk of
   E(M) reduces to a walk of E(m), for every length. `Praw_sub_walks_5`, `Praw_sub_walks_7`
   apply it with M = 3m, so P_k(m) ⊆ W_k(m) for m = 5 and m = 7 and every k (proved-lean);
   the general case, every m >= 2, is `Praw_sub_walks` in `Proj.lean` (T-0021).
-/
namespace RowlandMod15

/-- Two lists with the same members, checked by `contains` in both directions. -/
theorem mem_iff_of_all_contains {α : Type} [BEq α] [LawfulBEq α] (F L : List α)
    (h1 : F.all (fun w => L.contains w) = true) (h2 : L.all (fun w => F.contains w) = true) :
    ∀ w, w ∈ F ↔ w ∈ L := by
  intro w
  rw [List.all_eq_true] at h1 h2
  exact ⟨fun h => List.contains_iff_mem.mp (h1 w h), fun h => List.contains_iff_mem.mp (h2 w h)⟩

/-- Gap 1 (proved-lean): P_2(5) = T25 as sets. -/
theorem P2_5_eq_T25 : ∀ w, w ∈ P2 5 ↔ w ∈ T25 :=
  mem_iff_of_all_contains _ _ (by decide +kernel) (by decide +kernel)

/-- The complement of a filter inside its list. -/
theorem mem_diff_filter {α : Type} (W : List α) (p : α → Bool) (w : α) :
    (w ∈ W ∧ w ∉ W.filter p) ↔ w ∈ W.filter (fun x => !p x) := by
  rw [List.mem_filter, List.mem_filter]
  cases p w <;> simp

/-- Gap 2 (proved-lean): W_2(5) is duplicate-free and W_2(5) minus T25 is exactly the three
excluded triples (0, 4, 0), (0, 4, 2), (0, 4, 4). -/
theorem W2_5_diff_T25 : (walksAux (E 5) 1).Nodup ∧
    ∀ w, (w ∈ walksAux (E 5) 1 ∧ w ∉ T25) ↔ w ∈ ([[0, 4, 0], [0, 4, 2], [0, 4, 4]] : List (List Nat)) := by
  refine ⟨nodup_of_code codeW (by decide +kernel), fun w => ?_⟩
  unfold T25
  rw [mem_diff_filter]
  exact mem_iff_of_all_contains _ _ (by decide +kernel) (by decide +kernel) w

/-- Gap 2, last part (proved-lean): (0, 4, 3) is not a walk of E(5), so T25 omits exactly three
walks of W_2(5). -/
theorem not_mem_W2_5_043 : [0, 4, 3] ∉ walksAux (E 5) 1 := by
  intro h
  have : (walksAux (E 5) 1).contains [0, 4, 3] = true := List.contains_iff_mem.mpr h
  revert this
  decide +kernel

/-- Gap 3 (proved-lean): walks project to walks when edges project to edges. -/
theorem walks_proj {M m : Nat} (hE : ∀ e ∈ E M, (e.1 % m, e.2 % m) ∈ E m) :
    ∀ k, ∀ w ∈ walksAux (E M) k, w.map (· % m) ∈ walksAux (E m) k := by
  intro k
  induction k with
  | zero =>
    intro w hw
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
    exact List.mem_map.mpr ⟨_, hE e he, rfl⟩
  | succ k ih =>
    intro w hw
    unfold walksAux at hw ⊢
    obtain ⟨e, he, hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    obtain ⟨hv, hh⟩ := List.mem_filter.mp hv
    refine List.mem_flatMap.mpr ⟨_, hE e he, List.mem_map.mpr ⟨v.map (· % m), ?_, rfl⟩⟩
    refine List.mem_filter.mpr ⟨ih v hv, ?_⟩
    have hh' : v.head? = some e.2 := by simpa using hh
    cases v with
    | nil => simp at hh'
    | cons a v =>
      simp only [List.head?_cons, Option.some.injEq] at hh'
      simp [hh']

theorem edges_proj_15_5 : (E 15).all (fun e => (E 5).contains (e.1 % 5, e.2 % 5)) = true := by
  decide +kernel

theorem edges_proj_21_7 : (E 21).all (fun e => (E 7).contains (e.1 % 7, e.2 % 7)) = true := by
  decide +kernel

theorem edges_proj {M m : Nat} (h : (E M).all (fun e => (E m).contains (e.1 % m, e.2 % m)) = true) :
    ∀ e ∈ E M, (e.1 % m, e.2 % m) ∈ E m :=
  fun e he => List.contains_iff_mem.mp (List.all_eq_true.mp h e he)

/-- P_k(5) ⊆ W_k(5) for every number k + 1 of edges (proved-lean). -/
theorem Praw_sub_walks_5 : ∀ k, ∀ w ∈ Praw 5 k, w ∈ walksAux (E 5) k := by
  intro k w hw
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
  exact walks_proj (edges_proj edges_proj_15_5) k v hv

/-- P_k(7) ⊆ W_k(7) for every number k + 1 of edges (proved-lean). -/
theorem Praw_sub_walks_7 : ∀ k, ∀ w ∈ Praw 7 k, w ∈ walksAux (E 7) k := by
  intro k w hw
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
  exact walks_proj (edges_proj edges_proj_21_7) k v hv

end RowlandMod15
