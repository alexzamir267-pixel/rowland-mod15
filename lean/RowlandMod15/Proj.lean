import RowlandMod15.Gaps
/-
T-0021: the inclusion P_k(m) ⊆ W_k(m) of Section 5 for every modulus.

`edge_proj`: if m ∣ M, m >= 2 and M / m is odd (stated as: 2 ∣ M implies 2 ∣ m), then every
edge of E(M) reduces mod m to an edge of E(m). With M = 3m the parity condition always holds,
so `edge_proj_3m` needs only m >= 2; the task's extra hypotheses (m odd, 3 ∤ m) are not used.
`Praw_sub_walks` combines it with `walks_proj` (T-0018): Praw m k ⊆ walksAux (E m) k for every
m >= 2 and every k. `Praw_sub_walks_5_gen` and `Praw_sub_walks_7_gen` rederive the two cases
of `Gaps.lean` from the general theorem.

The parity condition is needed: E(10) does not reduce into E(5) (the edge (0, 1) of E(10),
a step by p = 2, becomes (0, 1), which is not an edge of E(5)); `checks/WrongProj.lean`
asserts the opposite and must fail.
-/
namespace RowlandMod15

/-- Members of the list E(M) come from `succs`. -/
theorem mem_E_inv {M r t : Nat} (h : (r, t) ∈ E M) : r < M ∧ t ∈ succs M r := by
  unfold E at h
  obtain ⟨r', hr', h'⟩ := List.mem_flatMap.mp h
  obtain ⟨t', ht', he⟩ := List.mem_map.mp h'
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨List.mem_range.mp hr', ht'⟩

theorem isPrimeB_lpf {p : Nat} (h : isPrimeB p = true) : 2 ≤ p ∧ lpf p = p := by
  unfold isPrimeB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h

theorem add_dvd_mod (a : Nat) {M m : Nat} (h : m ∣ M) : (a + M) % m = a % m := by
  obtain ⟨k, rfl⟩ := h
  exact Nat.add_mul_mod_self_left a m k

/-- The gcd with m divides the gcd with M when m ∣ M. -/
theorem gcd_dvd_gcd_of_dvd {a m M : Nat} (h : m ∣ M) : Nat.gcd a m ∣ Nat.gcd a M :=
  Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_trans (Nat.gcd_dvd_right _ _) h)

/-- A prime p (in the sense of `isPrimeB`) with p ∤ m is prime to m. -/
theorem gcd_prime_eq_one {p m : Nat} (hp : isPrimeB p = true) (hpm : m % p ≠ 0) :
    Nat.gcd p m = 1 := by
  obtain ⟨hp2, hlp⟩ := isPrimeB_lpf hp
  have hpos : 0 < Nat.gcd p m := Nat.gcd_pos_of_pos_left _ (by omega)
  by_cases h1 : Nat.gcd p m = 1
  · exact h1
  · have hg2 : 2 ≤ Nat.gcd p m := by omega
    have hle := (lpf_spec p hp2).2.2 _ hg2 (Nat.gcd_dvd_left _ _)
    have hge := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left p m)
    have heq : Nat.gcd p m = p := by omega
    exact absurd (Nat.mod_eq_zero_of_dvd (heq ▸ Nat.gcd_dvd_right p m)) hpm

/-- Edges project to edges (proved-lean): if m >= 2, m ∣ M and 2 ∣ M implies 2 ∣ m, every
edge (r, t) of E(M) gives the edge (r mod m, t mod m) of E(m). -/
theorem edge_proj {M m : Nat} (hm : 2 ≤ m) (hdvd : m ∣ M) (h2 : M % 2 = 0 → m % 2 = 0) :
    ∀ e ∈ E M, (e.1 % m, e.2 % m) ∈ E m := by
  rintro ⟨r, t⟩ he
  obtain ⟨hrM, ht⟩ := mem_E_inv he
  have hMpos : 0 < M := by omega
  have hmM : m ≤ M := Nat.le_of_dvd hMpos hdvd
  show (r % m, t % m) ∈ E m
  apply mem_E (Nat.mod_lt _ (by omega))
  unfold edgeB
  unfold succs at ht
  by_cases hA : M % 3 = 0 ∧ r % 3 = 1
  · rw [if_pos hA] at ht; simp at ht
  rw [if_neg hA] at ht
  have hA' : ¬ (m % 3 = 0 ∧ r % m % 3 = 1) := by
    rintro ⟨h3, h1⟩
    apply hA
    have h3m : 3 ∣ m := Nat.dvd_of_mod_eq_zero h3
    refine ⟨Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h3m hdvd), ?_⟩
    rw [Nat.mod_mod_of_dvd r h3m] at h1; exact h1
  rw [if_neg hA']
  have hg : Nat.gcd (r % m) m = Nat.gcd r m := gcd_mod_left r m
  have hgdvd : Nat.gcd r m ∣ Nat.gcd r M := gcd_dvd_gcd_of_dvd hdvd
  by_cases hB : Nat.gcd r M = 1
  · -- r prime to M: a step by a unit u of Z/M
    rw [if_pos hB] at ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    obtain ⟨_, hcop⟩ := List.mem_filter.mp hu
    have hcop : Nat.gcd u M = 1 := beq_iff_eq.mp hcop
    have hu1 : 1 ≤ u := by
      rcases Nat.eq_zero_or_pos u with h0 | h0
      · subst h0; rw [Nat.gcd_zero_left] at hcop; omega
      · exact h0
    have hrm1 : Nat.gcd (r % m) m = 1 := by
      rw [hg]; rw [hB] at hgdvd; exact Nat.dvd_one.mp hgdvd
    rw [if_pos hrm1, List.any_eq_true]
    refine ⟨u % m, List.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
    have hum : Nat.gcd (u % m) m = 1 := by
      rw [gcd_mod_left]
      have := gcd_dvd_gcd_of_dvd (a := u) hdvd
      rw [hcop] at this; exact Nat.dvd_one.mp this
    have htm : (r + u + M - 1) % M % m = (r % m + u % m + m - 1) % m := by
      rw [Nat.mod_mod_of_dvd _ hdvd, shift_mod2 r u m hu1 (by omega)]
      have e : r + u + M - 1 = (r + u - 1) + M := by omega
      rw [e, add_dvd_mod _ hdvd]
    simp [hum, htm]
  · -- r shares a prime with M: a step by p = lpf(gcd(r, M)) or by a smaller prime p ∤ M
    rw [if_neg hB] at ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hp, hpc⟩ := List.mem_filter.mp hp
    have hpQ := List.mem_range.mp hp
    have hGpos : 0 < Nat.gcd r M := Nat.gcd_pos_of_pos_right _ hMpos
    have hG2 : 2 ≤ Nat.gcd r M := by omega
    obtain ⟨hQd, hQ2, hQmin⟩ := lpf_spec _ hG2
    have hQr : lpf (Nat.gcd r M) ∣ r := Nat.dvd_trans hQd (Nat.gcd_dvd_left _ _)
    have hQM : lpf (Nat.gcd r M) ∣ M := Nat.dvd_trans hQd (Nat.gcd_dvd_right _ _)
    have hpc' : p = lpf (Nat.gcd r M) ∨ (3 ≤ p ∧ isPrimeB p = true ∧ M % p ≠ 0) := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
        bne_iff_ne, ne_eq] at hpc
      exact hpc.elim Or.inl (fun h => Or.inr ⟨h.1.1, h.1.2, h.2⟩)
    have hp1 : 1 ≤ p := by rcases hpc' with h | h <;> omega
    have htm : (r + p + M - 1) % M % m = (r + p - 1) % m := by
      rw [Nat.mod_mod_of_dvd _ hdvd]
      have e : r + p + M - 1 = (r + p - 1) + M := by omega
      rw [e, add_dvd_mod _ hdvd]
    by_cases hrm1 : Nat.gcd (r % m) m = 1
    · -- the reduction is prime to m: use the unit p mod m
      rw [if_pos hrm1, List.any_eq_true]
      refine ⟨p % m, List.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
      have hpm : Nat.gcd (p % m) m = 1 := by
        rw [gcd_mod_left]
        rcases hpc' with h | ⟨_, hprime, hMp⟩
        · have d : Nat.gcd p m ∣ Nat.gcd r m :=
            Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (h ▸ hQr)) (Nat.gcd_dvd_right _ _)
          rw [← hg, hrm1] at d; exact Nat.dvd_one.mp d
        · apply gcd_prime_eq_one hprime
          intro h0
          exact hMp (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0) hdvd))
      have e2 : (r % m + p % m + m - 1) % m = (r + p - 1) % m := shift_mod2 r p m hp1 (by omega)
      simp [hpm, htm, e2]
    · -- the reduction shares a prime with m: use p itself
      rw [if_neg hrm1, List.any_eq_true, hg]
      rw [hg] at hrm1
      have hgpos : 0 < Nat.gcd r m := Nat.gcd_pos_of_pos_right _ (by omega)
      have hg2 : 2 ≤ Nat.gcd r m := by omega
      obtain ⟨hqd, hq2, hqmin⟩ := lpf_spec _ hg2
      have hQq : lpf (Nat.gcd r M) ≤ lpf (Nat.gcd r m) :=
        hQmin _ hq2 (Nat.dvd_trans hqd hgdvd)
      refine ⟨p, List.mem_range.mpr (by omega), ?_⟩
      have e2 : (r % m + p + m - 1) % m = (r + p - 1) % m := shift_mod r p m hp1 (by omega)
      have hcond : p = lpf (Nat.gcd r m) ∨ (3 ≤ p ∧ isPrimeB p = true ∧ m % p ≠ 0) := by
        rcases hpc' with h | ⟨h3, hprime, hMp⟩
        · by_cases hEq : lpf (Nat.gcd r M) = lpf (Nat.gcd r m)
          · exact Or.inl (h.trans hEq)
          · right
            have hlt : lpf (Nat.gcd r M) < lpf (Nat.gcd r m) := by omega
            have hQm : m % lpf (Nat.gcd r M) ≠ 0 := by
              intro h0
              have := hqmin _ hQ2 (Nat.dvd_gcd hQr (Nat.dvd_of_mod_eq_zero h0))
              omega
            have hQ3 : 3 ≤ lpf (Nat.gcd r M) := by
              by_cases hQ2' : lpf (Nat.gcd r M) = 2
              · rw [hQ2'] at hQM hQm
                exact absurd (h2 (Nat.mod_eq_zero_of_dvd hQM)) hQm
              · omega
            have hprime : isPrimeB (lpf (Nat.gcd r M)) = true := by
              unfold isPrimeB; rw [lpf_lpf hG2]; simp [hQ2]
            subst h
            exact ⟨hQ3, hprime, hQm⟩
        · refine Or.inr ⟨h3, hprime, ?_⟩
          intro h0
          exact hMp (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0) hdvd))
      rcases hcond with h | ⟨h3, hprime, hmp⟩
      · rw [htm, e2, h]; simp
      · rw [htm, e2]; simp [h3, hprime, hmp]

/-- T-0021 (proved-lean): every edge of E(3m) reduces mod m to an edge of E(m), for every
m >= 2. The task statement assumed m odd and 3 ∤ m; neither is needed. -/
theorem edge_proj_3m {m : Nat} (hm : 2 ≤ m) : ∀ e ∈ E (3 * m), (e.1 % m, e.2 % m) ∈ E m :=
  edge_proj hm (Nat.dvd_mul_left m 3) (by omega)

/-- P_k(m) ⊆ W_k(m) for every m >= 2 and every number k + 1 of edges (proved-lean). -/
theorem Praw_sub_walks {m : Nat} (hm : 2 ≤ m) : ∀ k, ∀ w ∈ Praw m k, w ∈ walksAux (E m) k := by
  intro k w hw
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
  exact walks_proj (edge_proj_3m hm) k v hv

/-- The cases m = 5 and m = 7 of `Gaps.lean`, rederived from the general theorem. -/
theorem Praw_sub_walks_5_gen : ∀ k, ∀ w ∈ Praw 5 k, w ∈ walksAux (E 5) k :=
  Praw_sub_walks (by decide)
theorem Praw_sub_walks_7_gen : ∀ k, ∀ w ∈ Praw 7 k, w ∈ walksAux (E 7) k :=
  Praw_sub_walks (by decide)

end RowlandMod15
