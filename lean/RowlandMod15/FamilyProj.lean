import RowlandMod15.Proj
import RowlandMod15.Window

/-!
# T-0049: claim 18 of `admissible/NOTE.md` (edge-level Proposition 7e)

Let p >= 5 with p % 3 = 2, m >= p + 2, and M odd with m ∣ M and 3 p ∣ M. Then no walk
(r0, ..., r4) of the edge list E(M) reduces mod m to w_p(m) = (0, p - 1, p + 1, 0, p - 1):
`family_proj`. So w_p(m) is not in P_4^M(m), the set of reductions of these walks.

Primality of p is not assumed. The proof follows the NOTE:

* `step_rule`: an edge (r, t) of E(M) with r ≡ 0 and t ≡ p - 1 (mod m) is a step by p = lpf
  (gcd (r, M)); hence p ∣ r, r % 3 = 2 and t = (r + p - 1) mod M.
* From r0 the walk is forced: r1 ≡ 0 (mod 3), so r2 = r1 + 2 (mod M) and r2 ≡ 1 (mod p).
* The step from r2 adds u - 1 with p ∤ u, so r3 ≢ 0 (mod p); but `step_rule` applied to
  (r3, r4) gives p ∣ r3.

The divisibility p ∣ M is needed: for M = lcm(15, 13) = 195, p = 11, m = 13 the walk
(26, 36, 38, 104, 114) of E(195) reduces to (0, 10, 12, 0, 10) (`walk195`,
`family_proj_needs_p`). `checks/WrongFamilyProj.lean` must fail.
-/

namespace RowlandMod15

/-- Inversion for walks with one more edge. -/
theorem walksAux_succ_inv {E : List (Nat × Nat)} {k : Nat} {w : List Nat}
    (h : w ∈ walksAux E (k + 1)) :
    ∃ e ∈ E, ∃ v ∈ walksAux E k, v.head? = some e.2 ∧ w = e.1 :: v := by
  unfold walksAux at h
  obtain ⟨e, he, h'⟩ := List.mem_flatMap.mp h
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h'
  obtain ⟨hv, hh⟩ := List.mem_filter.mp hv
  exact ⟨e, he, v, hv, beq_iff_eq.mp hh, rfl⟩

theorem walksAux_zero_inv {E : List (Nat × Nat)} {w : List Nat} (h : w ∈ walksAux E 0) :
    ∃ e ∈ E, w = [e.1, e.2] := by
  unfold walksAux at h
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
  exact ⟨e, he, rfl⟩

/-- A walk with four edges is a list of five residues whose consecutive pairs are edges. -/
theorem walk4_inv {E : List (Nat × Nat)} {w : List Nat} (h : w ∈ walksAux E 3) :
    ∃ r0 r1 r2 r3 r4, w = [r0, r1, r2, r3, r4] ∧ (r0, r1) ∈ E ∧ (r1, r2) ∈ E ∧
      (r2, r3) ∈ E ∧ (r3, r4) ∈ E := by
  obtain ⟨⟨a, b⟩, hab, v, hv, hvh, rfl⟩ := walksAux_succ_inv h
  obtain ⟨⟨b', c'⟩, hbc, v', hv', hvh', rfl⟩ := walksAux_succ_inv hv
  obtain ⟨⟨c'', d⟩, hcd, v'', hv'', hvh'', rfl⟩ := walksAux_succ_inv hv'
  obtain ⟨⟨d', e⟩, hde, rfl⟩ := walksAux_zero_inv hv''
  simp only [List.head?_cons, Option.some.injEq] at hvh hvh' hvh''
  subst hvh hvh' hvh''
  exact ⟨_, _, _, _, _, rfl, hab, hbc, hcd, hde⟩

/-- Building a walk from its edges. -/
theorem walk_cons {E : List (Nat × Nat)} {k a b : Nat} {v : List Nat} (he : (a, b) ∈ E)
    (hv : v ∈ walksAux E k) (hh : v.head? = some b) : a :: v ∈ walksAux E (k + 1) := by
  unfold walksAux
  refine List.mem_flatMap.mpr ⟨(a, b), he, List.mem_map.mpr ⟨v, ?_, rfl⟩⟩
  exact List.mem_filter.mpr ⟨hv, by simp [hh]⟩

theorem walk4_of_edges {E : List (Nat × Nat)} {r0 r1 r2 r3 r4 : Nat} (h01 : (r0, r1) ∈ E)
    (h12 : (r1, r2) ∈ E) (h23 : (r2, r3) ∈ E) (h34 : (r3, r4) ∈ E) :
    [r0, r1, r2, r3, r4] ∈ walksAux E 3 := by
  have w0 : [r3, r4] ∈ walksAux E 0 := List.mem_map.mpr ⟨(r3, r4), h34, rfl⟩
  exact walk_cons h01 (walk_cons h12 (walk_cons h23 w0 rfl) rfl) rfl

/-- Successors in E(M) when r shares a factor with M (and M % 3 = 0 → r % 3 ≠ 1). -/
theorem succ_shared {M r t : Nat} (ht : t ∈ succs M r) (hg : Nat.gcd r M ≠ 1) :
    ¬ (M % 3 = 0 ∧ r % 3 = 1) ∧ ∃ q, q < lpf (Nat.gcd r M) + 1 ∧
      (q = lpf (Nat.gcd r M) ∨ (3 ≤ q ∧ isPrimeB q = true ∧ M % q ≠ 0)) ∧
      t = (r + q + M - 1) % M := by
  unfold succs at ht
  by_cases hA : M % 3 = 0 ∧ r % 3 = 1
  · rw [if_pos hA] at ht; simp at ht
  rw [if_neg hA, if_neg hg] at ht
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
  obtain ⟨hq, hqc⟩ := List.mem_filter.mp hq
  refine ⟨hA, q, List.mem_range.mp hq, ?_, rfl⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at hqc
  exact hqc.elim Or.inl (fun h => Or.inr ⟨h.1.1, h.1.2, h.2⟩)

/-- Step rule of claim 18: an edge (r, t) of E(M) with r ≡ 0 and t ≡ p - 1 (mod m) is a step
by p = lpf (gcd (r, M)). -/
theorem step_rule {M m p r t : Nat} (hp5 : 5 ≤ p) (hm : p + 2 ≤ m) (hmM : m ∣ M)
    (hpM : p ∣ M) (h3M : 3 ∣ M) (he : (r, t) ∈ E M) (h0 : r % m = 0) (h1 : t % m = p - 1) :
    p ∣ r ∧ r % 3 = 2 ∧ t = (r + p + M - 1) % M := by
  obtain ⟨hrM, ht⟩ := mem_E_inv he
  have hMpos : 0 < M := by omega
  have hmG : m ∣ Nat.gcd r M := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) hmM
  have hGpos : 0 < Nat.gcd r M := Nat.gcd_pos_of_pos_right _ hMpos
  have hmle : m ≤ Nat.gcd r M := Nat.le_of_dvd hGpos hmG
  have hG2 : 2 ≤ Nat.gcd r M := by omega
  obtain ⟨hA, q, hq, hqc, rfl⟩ := succ_shared ht (by omega)
  obtain ⟨hQd, hQ2, hQmin⟩ := lpf_spec _ hG2
  have hQm : lpf (Nat.gcd r M) ≤ m := hQmin m (by omega) hmG
  have hq2 : 2 ≤ q := by rcases hqc with h | h <;> omega
  -- t ≡ q - 1 (mod m), and q - 1 < m, so q = p
  have htm : (r + q + M - 1) % M % m = (q - 1) % m := by
    rw [Nat.mod_mod_of_dvd _ hmM]
    have e : r + q + M - 1 = r + ((q - 1) + M) := by omega
    rw [e, mod_add_of_zero h0, add_dvd_mod _ hmM]
  rw [htm, Nat.mod_eq_of_lt (by omega)] at h1
  have hqp : q = p := by omega
  subst hqp
  have hlp : q = lpf (Nat.gcd r M) := by
    rcases hqc with h | ⟨_, _, hMq⟩
    · exact h
    · exact absurd (Nat.mod_eq_zero_of_dvd hpM) hMq
  have hpr : q ∣ r := hlp ▸ Nat.dvd_trans hQd (Nat.gcd_dvd_left _ _)
  have hM3 : M % 3 = 0 := Nat.mod_eq_zero_of_dvd h3M
  have hr3 : r % 3 = 2 := by
    have hn1 : r % 3 ≠ 1 := fun h => hA ⟨hM3, h⟩
    have hn0 : r % 3 ≠ 0 := by
      intro h
      have := hQmin 3 (by decide) (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) h3M)
      omega
    omega
  exact ⟨hpr, hr3, rfl⟩

/-- Claim 18 of `admissible/NOTE.md` (proved-lean): for p >= 5 with p % 3 = 2, m >= p + 2,
M odd, m ∣ M and 3 p ∣ M, the window (0, p - 1, p + 1, 0, p - 1) mod m is not the reduction
of any walk with four edges in E(M). -/
theorem family_proj (p m M : Nat) (hp5 : 5 ≤ p) (hp3 : p % 3 = 2) (hm : p + 2 ≤ m)
    (hmM : m ∣ M) (h3pM : 3 * p ∣ M) (hodd : M % 2 = 1) :
    [0, p - 1, p + 1, 0, p - 1] ∉ (walksAux (E M) 3).map (fun w => w.map (· % m)) := by
  intro hw
  obtain ⟨w, hw, hred⟩ := List.mem_map.mp hw
  obtain ⟨r0, r1, r2, r3, r4, rfl, e01, e12, e23, e34⟩ := walk4_inv hw
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at hred
  obtain ⟨h0, h1, h2, h3, h4, -⟩ := hred
  have hpM : p ∣ M := Nat.dvd_trans (Nat.dvd_mul_left p 3) h3pM
  have h3M : 3 ∣ M := Nat.dvd_trans (Nat.dvd_mul_right 3 p) h3pM
  have hMpos : 0 < M := by omega
  -- first step: a step by p from r0
  obtain ⟨hpr0, hr03, hr1⟩ := step_rule hp5 hm hmM hpM h3M e01 h0 h1
  -- r1 ≡ 0 (mod 3) and r1 ≡ p - 1 (mod p)
  have hr13 : r1 % 3 = 0 := by
    rw [hr1, Nat.mod_mod_of_dvd _ h3M]
    have e : r0 + p + M - 1 = (r0 + p - 1) + M := by omega
    rw [e, add_dvd_mod _ h3M]
    omega
  have hr1p : r1 % p = p - 1 := by
    rw [hr1, Nat.mod_mod_of_dvd _ hpM]
    have e : r0 + p + M - 1 = r0 + ((p - 1) + M) := by omega
    rw [e, mod_add_of_zero (Nat.mod_eq_zero_of_dvd hpr0), add_dvd_mod _ hpM,
      Nat.mod_eq_of_lt (by omega)]
  -- second step: forced step by 3, so r2 = r1 + 2 (mod M) and r2 ≡ 1 (mod p)
  obtain ⟨_, ht12⟩ := mem_E_inv e12
  have hG1 : 3 ∣ Nat.gcd r1 M := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hr13) h3M
  have hG1pos : 0 < Nat.gcd r1 M := Nat.gcd_pos_of_pos_right _ hMpos
  have hG1le : 3 ≤ Nat.gcd r1 M := Nat.le_of_dvd hG1pos hG1
  have hne1 : Nat.gcd r1 M ≠ 1 := by omega
  obtain ⟨_, q, hq, hqc, hr2⟩ := succ_shared ht12 hne1
  have hG1odd : Nat.gcd r1 M % 2 = 1 := odd_of_dvd_odd hodd (Nat.gcd_dvd_right _ _)
  have hQ1 : lpf (Nat.gcd r1 M) = 3 := by
    have hG1two : 2 ≤ Nat.gcd r1 M := by omega
    obtain ⟨_, hQ2, hQmin⟩ := lpf_spec (Nat.gcd r1 M) hG1two
    have hle := hQmin 3 (by decide) hG1
    have ho := lpf_odd hG1two hG1odd
    omega
  have hq3 : q = 3 := by
    rcases hqc with h | ⟨h3, _, hMq⟩
    · omega
    · have : q = 3 := by omega
      subst this
      exact absurd (Nat.mod_eq_zero_of_dvd h3M) hMq
  subst hq3
  have hr2p : r2 % p = 1 := by
    rw [hr2, Nat.mod_mod_of_dvd _ hpM]
    have e : r1 + 3 + M - 1 = (r1 + 2) + M := by omega
    rw [e, add_dvd_mod _ hpM, ← Nat.mod_add_mod, hr1p]
    have e2 : p - 1 + 2 = p + 1 := by omega
    rw [e2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  -- last step: p ∣ r3 by the step rule
  obtain ⟨hpr3, _, _⟩ := step_rule hp5 hm hmM hpM h3M e34 h3 h4
  -- third step: r3 = r2 + u - 1 (mod M) with p ∤ u, so r3 ≡ u ≢ 0 (mod p)
  obtain ⟨_, ht23⟩ := mem_E_inv e23
  have key : ∀ u, 1 ≤ u → r3 = (r2 + u + M - 1) % M → p ∣ u := by
    intro u hu1 hr3
    have : r3 % p = u % p := by
      rw [hr3, Nat.mod_mod_of_dvd _ hpM]
      have e : r2 + u + M - 1 = (r2 + (u - 1)) + M := by omega
      rw [e, add_dvd_mod _ hpM, ← Nat.mod_add_mod, hr2p]
      have e2 : 1 + (u - 1) = u := by omega
      rw [e2]
    exact Nat.dvd_of_mod_eq_zero (this ▸ Nat.mod_eq_zero_of_dvd hpr3)
  by_cases hB : Nat.gcd r2 M = 1
  · -- r2 prime to M: u is a unit mod M, but p ∣ u and p ∣ M
    have ht23' := ht23
    unfold succs at ht23'
    by_cases hA : M % 3 = 0 ∧ r2 % 3 = 1
    · rw [if_pos hA] at ht23'; simp at ht23'
    rw [if_neg hA, if_pos hB] at ht23'
    obtain ⟨u, hu, hr3⟩ := List.mem_map.mp ht23'
    obtain ⟨_, hcop⟩ := List.mem_filter.mp hu
    have hcop : Nat.gcd u M = 1 := beq_iff_eq.mp hcop
    have hu1 : 1 ≤ u := by
      rcases Nat.eq_zero_or_pos u with h | h
      · subst h; rw [Nat.gcd_zero_left] at hcop; omega
      · exact h
    have hpu := key u hu1 hr3.symm
    have := Nat.le_of_dvd (by decide) (hcop ▸ Nat.dvd_gcd hpu hpM)
    omega
  · obtain ⟨_, u, _, huc, hr3⟩ := succ_shared ht23 hB
    have hG2pos : 0 < Nat.gcd r2 M := Nat.gcd_pos_of_pos_right _ hMpos
    obtain ⟨hQd, hQ2, _⟩ := lpf_spec (Nat.gcd r2 M) (by omega)
    rcases huc with hu | ⟨hu3, hprime, hMu⟩
    · -- u = lpf (gcd (r2, M)) divides r2 ≡ 1 (mod p)
      have hpu := key u (by omega) hr3
      have hpr2 : p ∣ r2 := Nat.dvd_trans hpu (hu ▸ Nat.dvd_trans hQd (Nat.gcd_dvd_left _ _))
      have := Nat.mod_eq_zero_of_dvd hpr2
      omega
    · -- u is a prime not dividing M; p ∣ u forces u = p, but p ∣ M
      have hpu := key u (by omega) hr3
      obtain ⟨hu2, hlu⟩ := isPrimeB_lpf hprime
      have hle := (lpf_spec u hu2).2.2 p (by omega) hpu
      have hge := Nat.le_of_dvd (by omega) hpu
      have hup : u = p := by omega
      subst hup
      exact hMu (Nat.mod_eq_zero_of_dvd hpM)

/-- The case of T-0036: p = 11, m = 13, M = 2,145 = 3 · 5 · 11 · 13. -/
example : [0, 10, 12, 0, 10] ∉ (walksAux (E 2145) 3).map (fun w => w.map (· % 13)) :=
  family_proj 11 13 2145 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- p = 5 (Proposition 7c at edge level), m = 7, M = 105. -/
example : [0, 4, 6, 0, 4] ∉ (walksAux (E 105) 3).map (fun w => w.map (· % 7)) :=
  family_proj 5 7 105 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Without p ∣ M the claim fails: (26, 36, 38, 104, 114) is a walk of E(195), and it
reduces mod 13 to (0, 10, 12, 0, 10). -/
theorem walk195 : [26, 36, 38, 104, 114] ∈ walksAux (E 195) 3 :=
  walk4_of_edges (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem family_proj_needs_p :
    [0, 10, 12, 0, 10] ∈ (walksAux (E 195) 3).map (fun w => w.map (· % 13)) :=
  List.mem_map.mpr ⟨_, walk195, by decide⟩

end RowlandMod15
