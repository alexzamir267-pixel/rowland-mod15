import RowlandMod15.Family
import RowlandMod15.FamilyProj

/-!
# T-0060: Proposition 7f (claims 24, 26 and 27 of `admissible/NOTE.md`)

Two families of length-4 windows that no admissible integer realises, at a residue a mod m
with gcd (a, m) > 1:

* claim 27 (`family_a_excluded`): (a, a + p - 1, a + p + 1, a, a + p - 1) for p >= 5 with
  p % 3 = 2 and m >= p + 2; for a = 0 this is Proposition 7e (`family_excluded`);
* claim 24 (`family_g_excluded`): g_{p,a}(m) = (a, a + p - 1, a - 2, a, a + p - 1) for
  p >= 5, m >= p + 2 and 3 ∣ m;
* claim 26 (`family_g_proj`): g_{p,a}(m) is not the reduction mod m of any walk with four
  edges in E(M) when M is odd, m ∣ M, p ∣ M and 3 ∣ m.

The residue a - 2 is written (a + m - 2) % m. Primality of p is not assumed, nor that m is
odd in claims 24 and 27, nor that every prime factor of gcd (a, m) exceeds p: the Lean
proofs need less than the NOTE. The common first step (`family_lpf_a`): if n ≡ a and
step n ≡ a + p - 1 (mod m), then gcd (a, m) ∣ n gives lpf n <= m, and comparing residues
gives lpf n = p.

The last step of claim 24 is shorter than in the NOTE: with q = lpf (step n), the states
are n, n + p - 1, n + p + q - 2, n + p + q; if lpf (n + p + q) = p then p ∣ q ∣ n + p - 1,
so p ∣ p - 1. That p ∣ M is needed in claim 26 is shown by `walk165`: the walk
(11, 17, 9, 11, 17) of E(165) realises g_{7,11}(33). `checks/WrongFamilyG.lean` must fail.
-/

namespace RowlandMod15

/-- Cancellation of a common summand below m. -/
theorem mod_cancel_small {m x u v : Nat} (hx : x < m) (hu : u < m) (hv : v < m)
    (h : (x + u) % m = (x + v) % m) : u = v := by
  have key : ∀ y, y < 2 * m → (y < m ∧ y % m = y) ∨ (m ≤ y ∧ y % m = y - m) := by
    intro y hy
    by_cases hlt : y < m
    · exact Or.inl ⟨hlt, Nat.mod_eq_of_lt hlt⟩
    · refine Or.inr ⟨by omega, ?_⟩
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rcases key (x + u) (by omega) with ⟨_, h1⟩ | ⟨_, h1⟩ <;>
    rcases key (x + v) (by omega) with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega

/-- If n ≡ a (mod m) then gcd (a, m) ∣ n. -/
theorem gcd_dvd_of_mod_eq {a m n : Nat} (h0 : n % m = a % m) : Nat.gcd a m ∣ n := by
  have hdm := Nat.gcd_dvd_right a m
  have h1 : Nat.gcd a m ∣ a % m := (Nat.dvd_mod_iff hdm).2 (Nat.gcd_dvd_left a m)
  rw [← h0] at h1
  exact (Nat.dvd_mod_iff hdm).1 h1

/-- (x + y) % m = (x % m + y) % m, used to compare residues of sums. -/
theorem add_mod_left_mod (x y m : Nat) : (x + y) % m = (x % m + y) % m :=
  (Nat.mod_add_mod x m y).symm

/-- First step of claims 24 and 27: n ≡ a and step n ≡ a + p - 1 (mod m), with
gcd (a, m) ≠ 1 and m >= p + 2, force lpf n = p. -/
theorem family_lpf_a {m p a n : Nat} (hp : 2 ≤ p) (hm : p + 2 ≤ m) (hg : Nat.gcd a m ≠ 1)
    (h : Inv n) (h0 : n % m = a % m) (h1 : step n % m = (a + p - 1) % m) : lpf n = p := by
  obtain ⟨h5, _, _⟩ := h
  have hn2 : 2 ≤ n := by omega
  obtain ⟨_, hl2, hmin⟩ := lpf_spec n hn2
  have hgpos : 0 < Nat.gcd a m := Nat.gcd_pos_of_pos_right _ (by omega)
  have hgle : Nat.gcd a m ≤ m := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right a m)
  have hle : lpf n ≤ m := Nat.le_trans (hmin _ (by omega) (gcd_dvd_of_mod_eq h0)) hgle
  have e1 : step n % m = (a % m + (lpf n - 1)) % m := by
    have e : step n = n + (lpf n - 1) := by
      show n + lpf n - 1 = n + (lpf n - 1)
      omega
    rw [e, add_mod_left_mod, h0]
  have e2 : (a + p - 1) % m = (a % m + (p - 1)) % m := by
    have e : a + p - 1 = a + (p - 1) := by omega
    rw [e, add_mod_left_mod]
  rw [e1, e2] at h1
  have := mod_cancel_small (Nat.mod_lt _ (by omega)) (by omega) (by omega) h1
  omega

/-! ### Claim 27: Proposition 7e at a residue a with gcd (a, m) > 1 -/

theorem family_two_a {m p a n : Nat} (hp5 : 5 ≤ p) (hp3 : p % 3 = 2) (hm : p + 2 ≤ m)
    (hg : Nat.gcd a m ≠ 1) (h : Inv n) (h0 : n % m = a % m)
    (h1 : step n % m = (a + p - 1) % m) : p ∣ n ∧ step (step n) = n + p + 1 := by
  have hlp := family_lpf_a (by omega) hm hg h h0 h1
  obtain ⟨h5, hodd, h3⟩ := h
  have hn2 : 2 ≤ n := by omega
  have hpn : p ∣ n := by
    have hd := (lpf_spec n hn2).1
    rw [hlp] at hd
    exact hd
  have hn3 : n % 3 = 2 := by
    rcases h3 with h3 | h3
    · have := lpf_eq_three hn2 hodd h3; omega
    · exact h3
  have hpodd : p % 2 = 1 := by
    have := lpf_odd hn2 hodd
    rw [hlp] at this
    exact this
  have hs1 : step n = n + p - 1 := by
    show n + lpf n - 1 = n + p - 1
    rw [hlp]
  have hq3 : lpf (step n) = 3 :=
    lpf_eq_three (by omega) (by omega) (by omega)
  have hs2 : step (step n) = n + p + 1 := by
    show step n + lpf (step n) - 1 = n + p + 1
    omega
  exact ⟨hpn, hs2⟩

/-- One-trajectory form of claim 27. -/
theorem family_step_a {m p a n : Nat} (hp5 : 5 ≤ p) (hp3 : p % 3 = 2) (hm : p + 2 ≤ m)
    (hg : Nat.gcd a m ≠ 1) (h : Inv n) (h0 : n % m = a % m)
    (h1 : step n % m = (a + p - 1) % m) (h0' : step (step (step n)) % m = a % m) :
    step (step (step (step n))) % m ≠ (a + p - 1) % m := by
  intro h1'
  obtain ⟨hpn, hs2⟩ := family_two_a hp5 hp3 hm hg h h0 h1
  have hInv2 : Inv (step (step n)) := step_inv (step_inv h)
  have hInv3 : Inv (step (step (step n))) := step_inv hInv2
  have hlp3 := family_lpf_a (by omega) hm hg hInv3 h0' h1'
  have hp3n : p ∣ step (step (step n)) := by
    have hc3 : 2 ≤ step (step (step n)) := by have := hInv3.1; omega
    have hd := (lpf_spec (step (step (step n))) hc3).1
    rw [hlp3] at hd
    exact hd
  have hc2 : 2 ≤ step (step n) := by have := hInv2.1; omega
  obtain ⟨hqd, _, _⟩ := lpf_spec (step (step n)) hc2
  have hs3 : step (step (step n)) = (n + p) + lpf (step (step n)) := by
    show step (step n) + lpf (step (step n)) - 1 = (n + p) + lpf (step (step n))
    omega
  rw [hs3] at hp3n
  have hnp : p ∣ n + p := Nat.dvd_add hpn (Nat.dvd_refl p)
  have hpq : p ∣ lpf (step (step n)) := dvd_right_of_dvd_add hnp hp3n
  have hpc2 : p ∣ (n + p) + 1 := by
    have := Nat.dvd_trans hpq hqd
    rw [hs2] at this
    exact this
  have hp1 : p ∣ 1 := dvd_right_of_dvd_add hnp hpc2
  have := Nat.le_of_dvd (by decide) hp1
  omega

/-- Claim 27 (proved-lean): for p >= 5 with p % 3 = 2, m >= p + 2 and gcd (a, m) ≠ 1, the
window (a, a + p - 1, a + p + 1, a, a + p - 1) mod m never occurs on the orbit: c k ≡ a,
c (k+1) ≡ a + p - 1 and c (k+3) ≡ a (mod m) imply c (k+4) ≢ a + p - 1 (mod m). -/
theorem family_a_excluded (p m a k : Nat) (hp5 : 5 ≤ p) (hp3 : p % 3 = 2) (hm : p + 2 ≤ m)
    (hg : Nat.gcd a m ≠ 1) (hk : 1 ≤ k) (h0 : c k % m = a % m)
    (h1 : c (k + 1) % m = (a + p - 1) % m) (h0' : c (k + 3) % m = a % m) :
    c (k + 4) % m ≠ (a + p - 1) % m := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact family_step_a hp5 hp3 hm hg (s_inv j) h0 h1 h0'

/-- The middle residue of claim 27 is forced: c (k+2) ≡ a + p + 1 (mod m). -/
theorem family_a_forced (p m a k : Nat) (hp5 : 5 ≤ p) (hp3 : p % 3 = 2) (hm : p + 2 ≤ m)
    (hg : Nat.gcd a m ≠ 1) (hk : 1 ≤ k) (h0 : c k % m = a % m)
    (h1 : c (k + 1) % m = (a + p - 1) % m) : c (k + 2) % m = (a + p + 1) % m := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h0s : s j % m = a % m := h0
  have h1s : step (s j) % m = (a + p - 1) % m := h1
  obtain ⟨_, hs2⟩ := family_two_a hp5 hp3 hm hg (s_inv j) h0s h1s
  show step (step (s j)) % m = (a + p + 1) % m
  rw [hs2, Nat.add_assoc, add_mod_left_mod, h0s, ← add_mod_left_mod, ← Nat.add_assoc]

/-- Proposition 7e (`family_excluded`) is the case a = 0. -/
example (p m k : Nat) (hp5 : 5 ≤ p) (hp3 : p % 3 = 2) (hm : p + 2 ≤ m) (hk : 1 ≤ k)
    (h0 : c k % m = 0) (h1 : c (k + 1) % m = (p - 1) % m) (h0' : c (k + 3) % m = 0) :
    c (k + 4) % m ≠ (p - 1) % m := by
  have hg : Nat.gcd 0 m ≠ 1 := by rw [Nat.gcd_zero_left]; omega
  have e : (0 + p - 1) % m = (p - 1) % m := by rw [Nat.zero_add]
  have := family_a_excluded p m 0 k hp5 hp3 hm hg hk (by rw [h0, Nat.zero_mod])
    (by rw [h1, e]) (by rw [h0', Nat.zero_mod])
  rwa [e] at this

/-- The instance of claim 23: (26, 36, 38, 26, 36) mod 39 (p = 11, a = 26). -/
example (k : Nat) (hk : 1 ≤ k) (h0 : c k % 39 = 26) (h1 : c (k + 1) % 39 = 36)
    (h0' : c (k + 3) % 39 = 26) : c (k + 4) % 39 ≠ 36 :=
  family_a_excluded 11 39 26 k (by decide) (by decide) (by decide) (by decide) hk h0 h1 h0'

/-! ### Claim 24: the second family g_{p,a}(m) = (a, a + p - 1, a - 2, a, a + p - 1) -/

/-- One-trajectory form of claim 24. -/
theorem family_g_step {m p a n : Nat} (hp5 : 5 ≤ p) (hm : p + 2 ≤ m) (h3m : 3 ∣ m)
    (hg : Nat.gcd a m ≠ 1) (h : Inv n) (h0 : n % m = a % m)
    (h1 : step n % m = (a + p - 1) % m) (h2 : step (step n) % m = (a + m - 2) % m)
    (h0' : step (step (step n)) % m = a % m) :
    step (step (step (step n))) % m ≠ (a + p - 1) % m := by
  intro h1'
  have hlp := family_lpf_a (by omega) hm hg h h0 h1
  have hInv1 := step_inv h
  have hInv2 := step_inv hInv1
  have hInv3 := step_inv hInv2
  obtain ⟨h5, hodd, h3⟩ := h
  have hn2 : 2 ≤ n := by omega
  have hpn : p ∣ n := by
    have hd := (lpf_spec n hn2).1
    rw [hlp] at hd
    exact hd
  have hn3 : n % 3 = 2 := by
    rcases h3 with h3 | h3
    · have := lpf_eq_three hn2 hodd h3; omega
    · exact h3
  have hs1 : step n = n + p - 1 := by
    show n + lpf n - 1 = n + p - 1
    rw [hlp]
  -- q = lpf (step n) divides step n
  have hc1 : 2 ≤ step n := by have := hInv1.1; omega
  obtain ⟨hqd, hq2, _⟩ := lpf_spec (step n) hc1
  have hs2 : step (step n) = n + p + lpf (step n) - 2 := by
    show step n + lpf (step n) - 1 = n + p + lpf (step n) - 2
    omega
  -- 3 ∣ step² n: its residue is a - 2 and a ≡ n ≡ 2 (mod 3)
  have hm3 : m % 3 = 0 := Nat.mod_eq_zero_of_dvd h3m
  have ea : n % 3 = a % 3 := by
    rw [← Nat.mod_mod_of_dvd n h3m, h0, Nat.mod_mod_of_dvd _ h3m]
  have e2 : step (step n) % 3 = (a + m - 2) % 3 := by
    rw [← Nat.mod_mod_of_dvd (step (step n)) h3m, h2, Nat.mod_mod_of_dvd _ h3m]
  have h23 : step (step n) % 3 = 0 := by rw [e2]; omega
  have hc2 : 2 ≤ step (step n) := by have := hInv2.1; omega
  have hr3 : lpf (step (step n)) = 3 := lpf_eq_three hc2 hInv2.2.1 h23
  have hs3 : step (step (step n)) = (n + p) + lpf (step n) := by
    show step (step n) + lpf (step (step n)) - 1 = (n + p) + lpf (step n)
    omega
  -- the last step is by p again
  have hlp3 := family_lpf_a (by omega) hm hg hInv3 h0' h1'
  have hp3n : p ∣ step (step (step n)) := by
    have hc3 : 2 ≤ step (step (step n)) := by have := hInv3.1; omega
    have hd := (lpf_spec (step (step (step n))) hc3).1
    rw [hlp3] at hd
    exact hd
  rw [hs3] at hp3n
  have hnp : p ∣ n + p := Nat.dvd_add hpn (Nat.dvd_refl p)
  have hpq : p ∣ lpf (step n) := dvd_right_of_dvd_add hnp hp3n
  have hpc1 : p ∣ n + (p - 1) := by
    have := Nat.dvd_trans hpq hqd
    rw [hs1] at this
    have e : n + p - 1 = n + (p - 1) := by omega
    rwa [e] at this
  have hp1 : p ∣ p - 1 := dvd_right_of_dvd_add hpn hpc1
  have := Nat.le_of_dvd (by omega) hp1
  omega

/-- Claim 24 (proved-lean): for p >= 5, m >= p + 2 with 3 ∣ m, and gcd (a, m) ≠ 1, the
window (a, a + p - 1, a - 2, a, a + p - 1) mod m never occurs on the orbit. -/
theorem family_g_excluded (p m a k : Nat) (hp5 : 5 ≤ p) (hm : p + 2 ≤ m) (h3m : 3 ∣ m)
    (hg : Nat.gcd a m ≠ 1) (hk : 1 ≤ k) (h0 : c k % m = a % m)
    (h1 : c (k + 1) % m = (a + p - 1) % m) (h2 : c (k + 2) % m = (a + m - 2) % m)
    (h0' : c (k + 3) % m = a % m) : c (k + 4) % m ≠ (a + p - 1) % m := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact family_g_step hp5 hm h3m hg (s_inv j) h0 h1 h2 h0'

/-- The instance of claim 23: (11, 17, 9, 11, 17) mod 33 (p = 7, a = 11). -/
example (k : Nat) (hk : 1 ≤ k) (h0 : c k % 33 = 11) (h1 : c (k + 1) % 33 = 17)
    (h2 : c (k + 2) % 33 = 9) (h0' : c (k + 3) % 33 = 11) : c (k + 4) % 33 ≠ 17 :=
  family_g_excluded 7 33 11 k (by decide) (by decide) (by decide) (by decide) hk h0 h1 h2 h0'

/-- The other instance of claim 23: (26, 32, 24, 26, 32) mod 39 (p = 7, a = 26). -/
example (k : Nat) (hk : 1 ≤ k) (h0 : c k % 39 = 26) (h1 : c (k + 1) % 39 = 32)
    (h2 : c (k + 2) % 39 = 24) (h0' : c (k + 3) % 39 = 26) : c (k + 4) % 39 ≠ 32 :=
  family_g_excluded 7 39 26 k (by decide) (by decide) (by decide) (by decide) hk h0 h1 h2 h0'

/-! ### Claim 26: the projection from M with p ∣ M removes g_{p,a}(m) -/

/-- Step rule at residue a: an edge (r, t) of E(M) with r ≡ a and t ≡ a + p - 1 (mod m),
gcd (a, m) ≠ 1 and p ∣ M is a step by p = lpf (gcd (r, M)). -/
theorem step_rule_a {M m p a r t : Nat} (hp5 : 5 ≤ p) (hm : p + 2 ≤ m) (hmM : m ∣ M)
    (hpM : p ∣ M) (h3M : 3 ∣ M) (hg : Nat.gcd a m ≠ 1) (he : (r, t) ∈ E M)
    (h0 : r % m = a % m) (h1 : t % m = (a + p - 1) % m) :
    p ∣ r ∧ r % 3 = 2 ∧ t = (r + p + M - 1) % M := by
  obtain ⟨hrM, ht⟩ := mem_E_inv he
  have hMpos : 0 < M := by omega
  have hgpos : 0 < Nat.gcd a m := Nat.gcd_pos_of_pos_right _ (by omega)
  have hgle : Nat.gcd a m ≤ m := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right a m)
  have hdG : Nat.gcd a m ∣ Nat.gcd r M :=
    Nat.dvd_gcd (gcd_dvd_of_mod_eq h0) (Nat.dvd_trans (Nat.gcd_dvd_right a m) hmM)
  have hGpos : 0 < Nat.gcd r M := Nat.gcd_pos_of_pos_right _ hMpos
  have hGge : Nat.gcd a m ≤ Nat.gcd r M := Nat.le_of_dvd hGpos hdG
  have hG2 : 2 ≤ Nat.gcd r M := by omega
  obtain ⟨hA, q, hq, hqc, rfl⟩ := succ_shared ht (by omega)
  obtain ⟨hQd, hQ2, hQmin⟩ := lpf_spec _ hG2
  have hQm : lpf (Nat.gcd r M) ≤ m :=
    Nat.le_trans (hQmin _ (by omega) hdG) hgle
  have hq2 : 2 ≤ q := by rcases hqc with h | h <;> omega
  -- t ≡ a + q - 1 (mod m) with q - 1 < m, so q = p
  have htm : (r + q + M - 1) % M % m = (a % m + (q - 1)) % m := by
    rw [Nat.mod_mod_of_dvd _ hmM]
    have e : r + q + M - 1 = (r + (q - 1)) + M := by omega
    rw [e, add_dvd_mod _ hmM, add_mod_left_mod, h0]
  have e2 : (a + p - 1) % m = (a % m + (p - 1)) % m := by
    have e : a + p - 1 = a + (p - 1) := by omega
    rw [e, add_mod_left_mod]
  rw [htm, e2] at h1
  have hqp' := mod_cancel_small (Nat.mod_lt _ (by omega)) (by omega) (by omega) h1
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

/-- Claim 26 (proved-lean): for p >= 5, m >= p + 2 with 3 ∣ m, gcd (a, m) ≠ 1, and M odd
with m ∣ M and p ∣ M, the window g_{p,a}(m) = (a, a + p - 1, a - 2, a, a + p - 1) mod m is
not the reduction of any walk with four edges in E(M). -/
theorem family_g_proj (p m M a : Nat) (hp5 : 5 ≤ p) (hm : p + 2 ≤ m) (h3m : 3 ∣ m)
    (hmM : m ∣ M) (hpM : p ∣ M) (hodd : M % 2 = 1) (hg : Nat.gcd a m ≠ 1) :
    [a % m, (a + p - 1) % m, (a + m - 2) % m, a % m, (a + p - 1) % m] ∉
      (walksAux (E M) 3).map (fun w => w.map (· % m)) := by
  intro hw
  obtain ⟨w, hw, hred⟩ := List.mem_map.mp hw
  obtain ⟨r0, r1, r2, r3, r4, rfl, e01, e12, e23, e34⟩ := walk4_inv hw
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at hred
  obtain ⟨h0, h1, h2, h3, h4, -⟩ := hred
  have h3M : 3 ∣ M := Nat.dvd_trans h3m hmM
  have hMpos : 0 < M := by omega
  obtain ⟨hpr0, _, hr1⟩ := step_rule_a hp5 hm hmM hpM h3M hg e01 h0 h1
  obtain ⟨hpr3, _, _⟩ := step_rule_a hp5 hm hmM hpM h3M hg e34 h3 h4
  -- r1 ≡ -1 (mod p)
  have hr1p : r1 % p = p - 1 := by
    rw [hr1, Nat.mod_mod_of_dvd _ hpM]
    have e : r0 + p + M - 1 = r0 + ((p - 1) + M) := by omega
    rw [e, mod_add_of_zero (Nat.mod_eq_zero_of_dvd hpr0), add_dvd_mod _ hpM,
      Nat.mod_eq_of_lt (by omega)]
  -- r2 ≡ 0 (mod 3): its residue is a - 2 and a ≡ r0 ≡ 2 (mod 3)
  have hr03 : r0 % 3 = 2 := (step_rule_a hp5 hm hmM hpM h3M hg e01 h0 h1).2.1
  have hm3 : m % 3 = 0 := Nat.mod_eq_zero_of_dvd h3m
  have ea : r0 % 3 = a % 3 := by
    rw [← Nat.mod_mod_of_dvd r0 h3m, h0, Nat.mod_mod_of_dvd _ h3m]
  have e2 : r2 % 3 = (a + m - 2) % 3 := by
    rw [← Nat.mod_mod_of_dvd r2 h3m, h2, Nat.mod_mod_of_dvd _ h3m]
  have hr23 : r2 % 3 = 0 := by rw [e2]; omega
  -- the step from r2 is by 3
  obtain ⟨_, ht23⟩ := mem_E_inv e23
  have hG2 : 3 ∣ Nat.gcd r2 M := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hr23) h3M
  have hG2pos : 0 < Nat.gcd r2 M := Nat.gcd_pos_of_pos_right _ hMpos
  have hG2le : 3 ≤ Nat.gcd r2 M := Nat.le_of_dvd hG2pos hG2
  obtain ⟨_, q, hq, hqc, hr3⟩ := succ_shared ht23 (by omega)
  have hG2odd : Nat.gcd r2 M % 2 = 1 := odd_of_dvd_odd hodd (Nat.gcd_dvd_right _ _)
  have hQ2 : lpf (Nat.gcd r2 M) = 3 := by
    have hG2two : 2 ≤ Nat.gcd r2 M := by omega
    obtain ⟨_, hQ2, hQmin⟩ := lpf_spec (Nat.gcd r2 M) hG2two
    have hle := hQmin 3 (by decide) hG2
    have ho := lpf_odd hG2two hG2odd
    omega
  have hq3 : q = 3 := by
    rcases hqc with h | ⟨h3, _, hMq⟩
    · omega
    · have : q = 3 := by omega
      subst this
      exact absurd (Nat.mod_eq_zero_of_dvd h3M) hMq
  subst hq3
  have hr3p : r3 % p = (r2 + 2) % p := by
    rw [hr3, Nat.mod_mod_of_dvd _ hpM]
    have e : r2 + 3 + M - 1 = (r2 + 2) + M := by omega
    rw [e, add_dvd_mod _ hpM]
  -- the step from r1 adds s - 1, and r3 ≡ r0 + p + s ≡ s (mod p), so p ∣ s
  obtain ⟨_, ht12⟩ := mem_E_inv e12
  have key : ∀ s, 1 ≤ s → r2 = (r1 + s + M - 1) % M → p ∣ s := by
    intro s hs hr2
    have : r3 % p = s % p := by
      rw [hr3p, add_mod_left_mod, hr2, Nat.mod_mod_of_dvd _ hpM]
      have e : r1 + s + M - 1 = (r1 + (s - 1)) + M := by omega
      rw [e, add_dvd_mod _ hpM, ← add_mod_left_mod, Nat.add_assoc, add_mod_left_mod, hr1p]
      have e3 : p - 1 + (s - 1 + 2) = s + p := by omega
      rw [e3, Nat.add_mod_right]
    exact Nat.dvd_of_mod_eq_zero (this ▸ Nat.mod_eq_zero_of_dvd hpr3)
  by_cases hB : Nat.gcd r1 M = 1
  · -- r1 prime to M: s is a unit mod M, but p ∣ s and p ∣ M
    have ht12' := ht12
    unfold succs at ht12'
    by_cases hA : M % 3 = 0 ∧ r1 % 3 = 1
    · rw [if_pos hA] at ht12'; simp at ht12'
    rw [if_neg hA, if_pos hB] at ht12'
    obtain ⟨u, hu, hr2⟩ := List.mem_map.mp ht12'
    obtain ⟨_, hcop⟩ := List.mem_filter.mp hu
    have hcop : Nat.gcd u M = 1 := beq_iff_eq.mp hcop
    have hu1 : 1 ≤ u := by
      rcases Nat.eq_zero_or_pos u with h | h
      · subst h; rw [Nat.gcd_zero_left] at hcop; omega
      · exact h
    have hpu := key u hu1 hr2.symm
    have := Nat.le_of_dvd (by decide) (hcop ▸ Nat.dvd_gcd hpu hpM)
    omega
  · obtain ⟨_, u, _, huc, hr2⟩ := succ_shared ht12 hB
    have hG1pos : 0 < Nat.gcd r1 M := Nat.gcd_pos_of_pos_right _ hMpos
    obtain ⟨hQd, hQ2', _⟩ := lpf_spec (Nat.gcd r1 M) (by omega)
    rcases huc with hu | ⟨hu3, hprime, hMu⟩
    · -- u = lpf (gcd (r1, M)) divides r1 ≡ -1 (mod p)
      have hpu := key u (by omega) hr2
      have hpr1 : p ∣ r1 :=
        Nat.dvd_trans hpu (hu ▸ Nat.dvd_trans hQd (Nat.gcd_dvd_left _ _))
      have := Nat.mod_eq_zero_of_dvd hpr1
      omega
    · -- u is a prime not dividing M; p ∣ u forces u = p, but p ∣ M
      have hpu := key u (by omega) hr2
      obtain ⟨hu2, hlu⟩ := isPrimeB_lpf hprime
      have hle := (lpf_spec u hu2).2.2 p (by omega) hpu
      have hge := Nat.le_of_dvd (by omega) hpu
      have hup : u = p := by omega
      subst hup
      exact hMu (Nat.mod_eq_zero_of_dvd hpM)

/-- m = 33, p = 7, a = 11: the projection from M0 · 7 = 1,155 removes (11, 17, 9, 11, 17). -/
example : [11, 17, 9, 11, 17] ∉ (walksAux (E 1155) 3).map (fun w => w.map (· % 33)) :=
  family_g_proj 7 33 1155 11 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- m = 39, p = 7, a = 26: the projection from 1,365 removes (26, 32, 24, 26, 32). -/
example : [26, 32, 24, 26, 32] ∉ (walksAux (E 1365) 3).map (fun w => w.map (· % 39)) :=
  family_g_proj 7 39 1365 26 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- Without p ∣ M claim 26 fails: (11, 17, 9, 11, 17) is itself a walk of E(165), so
g_{7,11}(33) lies in P_4^165(33). -/
theorem walk165 : [11, 17, 9, 11, 17] ∈ walksAux (E 165) 3 :=
  walk4_of_edges (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem family_g_proj_needs_p :
    [11, 17, 9, 11, 17] ∈ (walksAux (E 165) 3).map (fun w => w.map (· % 33)) :=
  List.mem_map.mpr ⟨_, walk165, by decide⟩

/-- Claim 29 (proved-lean): the window of claim 27, (a, a + p - 1, a + p + 1, a, a + p - 1)
mod m with gcd (a, m) ≠ 1, p >= 5, p % 3 = 2 and m >= p + 2, is not the reduction of any walk
with four edges in E(M) when M is odd, m ∣ M and 3 p ∣ M. For a = 0 this is `family_proj`. -/
theorem family_a_proj (p m M a : Nat) (hp5 : 5 ≤ p) (hp3 : p % 3 = 2) (hm : p + 2 ≤ m)
    (hmM : m ∣ M) (h3pM : 3 * p ∣ M) (hodd : M % 2 = 1) (hg : Nat.gcd a m ≠ 1) :
    [a % m, (a + p - 1) % m, (a + p + 1) % m, a % m, (a + p - 1) % m] ∉ (walksAux (E M) 3).map (fun w => w.map (· % m)) := by
  intro hw
  obtain ⟨w, hw, hred⟩ := List.mem_map.mp hw
  obtain ⟨r0, r1, r2, r3, r4, rfl, e01, e12, e23, e34⟩ := walk4_inv hw
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at hred
  obtain ⟨h0, h1, h2, h3, h4, -⟩ := hred
  have hpM : p ∣ M := Nat.dvd_trans (Nat.dvd_mul_left p 3) h3pM
  have h3M : 3 ∣ M := Nat.dvd_trans (Nat.dvd_mul_right 3 p) h3pM
  have hMpos : 0 < M := by omega
  -- first step: a step by p from r0
  obtain ⟨hpr0, hr03, hr1⟩ := step_rule_a hp5 hm hmM hpM h3M hg e01 h0 h1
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
  obtain ⟨hpr3, _, _⟩ := step_rule_a hp5 hm hmM hpM h3M hg e34 h3 h4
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

/-- m = 39, p = 11, a = 26: the projection from 195 · 11 = 2,145 removes (26, 36, 38, 26, 36). -/
example : [26, 36, 38, 26, 36] ∉ (walksAux (E 2145) 3).map (fun w => w.map (· % 39)) :=
  family_a_proj 11 39 2145 26 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- Without p ∣ M claim 29 fails: (26, 36, 38, 26, 36) is itself a walk of E(195). -/
theorem walk195_a : [26, 36, 38, 26, 36] ∈ walksAux (E 195) 3 :=
  walk4_of_edges (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem family_a_proj_needs_p :
    [26, 36, 38, 26, 36] ∈ (walksAux (E 195) 3).map (fun w => w.map (· % 39)) :=
  List.mem_map.mpr ⟨_, walk195_a, by decide⟩

end RowlandMod15
