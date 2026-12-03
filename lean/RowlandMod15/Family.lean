import RowlandMod15.Basic
import RowlandMod15.Window

/-!
# T-0039: Proposition 7e, the window (0, p - 1, p + 1, 0, p - 1) mod m

For p >= 5 with p % 3 = 2 and m >= p + 2, an admissible n with n ≡ 0 and
step n ≡ p - 1 (mod m) has lpf n = p, step² n = n + p + 1, and the next two states
are not ≡ (0, p - 1) (mod m). The case p = 5 is Proposition 7c (`window_excluded`,
`window_forced`).

Primality of p is not assumed: lpf n = p is derived from the residues. The last step
is the argument of the paper in a shorter form: if lpf (step³ n) = p, then p divides
step³ n - n - p = q = lpf (step² n), hence p divides step² n = n + p + 1, so p ∣ 1.
-/

namespace RowlandMod15

/-- If p ∣ a and p ∣ a + b then p ∣ b. -/
theorem dvd_right_of_dvd_add {p a b : Nat} (ha : p ∣ a) (hab : p ∣ a + b) : p ∣ b := by
  first
  | exact (Nat.dvd_add_right ha).1 hab
  | exact (Nat.dvd_add_iff_right ha).2 hab
  | exact (Nat.dvd_add_iff_right ha).1 hab
  | (have h := Nat.dvd_sub' hab ha; rwa [Nat.add_sub_cancel_left] at h)

/-- If n is admissible, m ∣ n, m >= p + 2, p >= 2 and step n ≡ p - 1 (mod m), then lpf n = p. -/
theorem family_lpf {m p n : Nat} (hp : 2 ≤ p) (hm : p + 2 ≤ m) (h : Inv n) (h0 : n % m = 0)
    (h1 : step n % m = (p - 1) % m) : lpf n = p := by
  obtain ⟨h5, _, _⟩ := h
  have hn2 : 2 ≤ n := by omega
  obtain ⟨_, hl2, hmin⟩ := lpf_spec n hn2
  have hle : lpf n ≤ m := hmin m (by omega) (Nat.dvd_of_mod_eq_zero h0)
  have he : step n = n + (lpf n - 1) := by
    show n + lpf n - 1 = n + (lpf n - 1)
    omega
  have hlt : lpf n - 1 < m := by omega
  have hplt : p - 1 < m := by omega
  rw [he, mod_add_of_zero h0, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hplt] at h1
  omega

/-- Two steps after 0 → p - 1 (mod m): p ∣ n and step² n = n + p + 1. -/
theorem family_two {m p n : Nat} (hp5 : 5 ≤ p) (hp3 : p % 3 = 2) (hm : p + 2 ≤ m)
    (h : Inv n) (h0 : n % m = 0) (h1 : step n % m = (p - 1) % m) :
    p ∣ n ∧ step (step n) = n + p + 1 := by
  have hlp := family_lpf (by omega) hm h h0 h1
  obtain ⟨h5, hodd, h3⟩ := h
  have hn2 : 2 ≤ n := by omega
  have hpn : p ∣ n := by
    have hd := (lpf_spec n hn2).1
    rw [hlp] at hd
    exact hd
  have hpodd : p % 2 = 1 := by
    have := lpf_odd hn2 hodd
    rw [hlp] at this
    exact this
  have hn3 : n % 3 = 2 := by
    rcases h3 with h3 | h3
    · have := lpf_eq_three hn2 hodd h3; omega
    · exact h3
  have hs1 : step n = n + p - 1 := by
    show n + lpf n - 1 = n + p - 1
    rw [hlp]
  have hq3 : lpf (step n) = 3 :=
    lpf_eq_three (by omega) (by omega) (by omega)
  have hs2 : step (step n) = n + p + 1 := by
    show step n + lpf (step n) - 1 = n + p + 1
    omega
  exact ⟨hpn, hs2⟩

/-- One-trajectory form of Proposition 7e. -/
theorem family_step {m p n : Nat} (hp5 : 5 ≤ p) (hp3 : p % 3 = 2) (hm : p + 2 ≤ m)
    (h : Inv n) (h0 : n % m = 0) (h1 : step n % m = (p - 1) % m)
    (h0' : step (step (step n)) % m = 0) :
    step (step (step (step n))) % m ≠ (p - 1) % m := by
  intro h1'
  obtain ⟨hpn, hs2⟩ := family_two hp5 hp3 hm h h0 h1
  have hInv2 : Inv (step (step n)) := step_inv (step_inv h)
  have hInv3 : Inv (step (step (step n))) := step_inv hInv2
  have hlp3 := family_lpf (by omega) hm hInv3 h0' h1'
  -- p divides step³ n
  have hp3n : p ∣ step (step (step n)) := by
    have hc3 : 2 ≤ step (step (step n)) := by have := hInv3.1; omega
    have hd := (lpf_spec (step (step (step n))) hc3).1
    rw [hlp3] at hd
    exact hd
  -- q = lpf (step² n) divides step² n, and step³ n = n + p + q
  have hc2 : 2 ≤ step (step n) := by have := hInv2.1; omega
  obtain ⟨hqd, hq2, _⟩ := lpf_spec (step (step n)) hc2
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

/-- Proposition 7e (proved-lean): for p >= 5 with p % 3 = 2 and m >= p + 2, the window
(0, p - 1, p + 1, 0, p - 1) mod m never occurs on the orbit. Stated as: c k ≡ 0,
c (k+1) ≡ p - 1 and c (k+3) ≡ 0 (mod m) imply c (k+4) ≢ p - 1 (mod m). -/
theorem family_excluded (p m k : Nat) (hp5 : 5 ≤ p) (hp3 : p % 3 = 2) (hm : p + 2 ≤ m)
    (hk : 1 ≤ k) (h0 : c k % m = 0) (h1 : c (k + 1) % m = (p - 1) % m)
    (h0' : c (k + 3) % m = 0) : c (k + 4) % m ≠ (p - 1) % m := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact family_step hp5 hp3 hm (s_inv j) h0 h1 h0'

/-- The middle residue is forced: c k ≡ 0 and c (k+1) ≡ p - 1 (mod m) imply
c (k+2) ≡ p + 1 (mod m). -/
theorem family_forced (p m k : Nat) (hp5 : 5 ≤ p) (hp3 : p % 3 = 2) (hm : p + 2 ≤ m)
    (hk : 1 ≤ k) (h0 : c k % m = 0) (h1 : c (k + 1) % m = (p - 1) % m) :
    c (k + 2) % m = (p + 1) % m := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h0s : s j % m = 0 := h0
  have h1s : step (s j) % m = (p - 1) % m := h1
  obtain ⟨_, hs2⟩ := family_two hp5 hp3 hm (s_inv j) h0s h1s
  show step (step (s j)) % m = (p + 1) % m
  rw [hs2, Nat.add_assoc, mod_add_of_zero h0s]

/-- Proposition 7c is the case p = 5. -/
example (m k : Nat) (hm : 7 ≤ m) (hk : 1 ≤ k) (h0 : c k % m = 0) (h4 : c (k + 1) % m = 4)
    (h0' : c (k + 3) % m = 0) : c (k + 4) % m ≠ 4 := by
  have h41 : (5 - 1) % m = 4 := Nat.mod_eq_of_lt (by omega)
  have := family_excluded 5 m k (by decide) (by decide) (by omega) hk h0
    (by rw [h4, h41]) h0'
  rwa [h41] at this

/-- The case p = 11, m = 13 found by T-0036: (0, 10, 12, 0, 10) mod 13 never occurs. -/
example (k : Nat) (hk : 1 ≤ k) (h0 : c k % 13 = 0) (h1 : c (k + 1) % 13 = 10)
    (h0' : c (k + 3) % 13 = 0) : c (k + 4) % 13 ≠ 10 :=
  family_excluded 11 13 k (by decide) (by decide) (by decide) hk h0 h1 h0'

/-- Why p % 3 = 2 is needed: for p = 7, m = 11 the admissible n = 77 has n ≡ 0,
step n ≡ 6 = p - 1 (mod 11) and lpf n = 7, but step² n = 165 ≡ 0, not p + 1 = 8. -/
example : 77 % 2 = 1 ∧ 77 % 3 = 2 ∧ lpf 77 = 7 ∧ step 77 % 11 = 6 ∧
    step (step 77) = 165 ∧ step (step 77) % 11 = 0 := by
  decide

end RowlandMod15
