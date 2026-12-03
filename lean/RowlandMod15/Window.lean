import RowlandMod15.Basic
import RowlandMod15.Seven

/-!
# T-0030: the window (0, 4, 6, 0, 4) is excluded modulo every m ≥ 7

Proposition 7b (T-0028) excludes the residues 0, 4, 6, 0, 4 mod 7 on five consecutive
states. The proof only uses that lpf c ≤ m when m ∣ c, so it works for every modulus
m ≥ 7, prime or not. For m prime to 15 the window is a projected walk of E(3m), and
the projection from 15m removes it (`window/check_window.py`).
-/

namespace RowlandMod15

theorem mod_add_of_zero {n a p : Nat} (h0 : n % p = 0) : (n + a) % p = a % p := by
  rw [Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod]

/-- If n is admissible, m ∣ n with m ≥ 7, and step n ≡ 4 (mod m), then lpf n = 5. -/
theorem zero_four_lpf {p n : Nat} (hp : 7 ≤ p) (h : Inv n) (h0 : n % p = 0)
    (h4 : step n % p = 4) : lpf n = 5 := by
  obtain ⟨h5, _, _⟩ := h
  have hn2 : 2 ≤ n := by omega
  obtain ⟨_, hl2, hmin⟩ := lpf_spec n hn2
  have hle : lpf n ≤ p := hmin p (by omega) (Nat.dvd_of_mod_eq_zero h0)
  have he : step n = n + (lpf n - 1) := by
    show n + lpf n - 1 = n + (lpf n - 1)
    omega
  have hlt : lpf n - 1 < p := by omega
  rw [he, mod_add_of_zero h0, Nat.mod_eq_of_lt hlt] at h4
  omega

/-- Two steps after 0 → 4 (mod m), m ≥ 7: step² n = n + 6, 5 ∣ n, and lpf (step² n) is
prime to 5. -/
theorem zero_four_two {p n : Nat} (hp : 7 ≤ p) (h : Inv n) (h0 : n % p = 0)
    (h4 : step n % p = 4) :
    step (step n) = n + 6 ∧ n % 5 = 0 ∧ lpf (step (step n)) % 5 ≠ 0 ∧
      2 ≤ lpf (step (step n)) := by
  have hp5 := zero_four_lpf hp h h0 h4
  obtain ⟨h5, hodd, h3⟩ := h
  have hn2 : 2 ≤ n := by omega
  have h5n : n % 5 = 0 := by
    have hd := (lpf_spec n hn2).1
    rw [hp5] at hd
    exact Nat.mod_eq_zero_of_dvd hd
  have hn3 : n % 3 = 2 := by
    rcases h3 with h3 | h3
    · have := lpf_eq_three hn2 hodd h3; omega
    · exact h3
  have hs1 : step n = n + 4 := by
    show n + lpf n - 1 = n + 4
    omega
  have hq3 : lpf (step n) = 3 :=
    lpf_eq_three (by omega) (by omega) (by omega)
  have hs2 : step (step n) = n + 6 := by
    show step n + lpf (step n) - 1 = n + 6
    omega
  have hc2 : 2 ≤ step (step n) := by omega
  have h52 : step (step n) % 5 ≠ 0 := by omega
  exact ⟨hs2, h5n, lpf_mod_ne (q := 5) hc2 h52, (lpf_spec _ hc2).2.1⟩

/-- One-trajectory form: for admissible n and m ≥ 7, the residues mod m of
n, step n, step² n, step³ n, step⁴ n are never 0, 4, 6, 0, 4. -/
theorem window_step {p n : Nat} (hp : 7 ≤ p) (h : Inv n) (h0 : n % p = 0)
    (h4 : step n % p = 4) (h0' : step (step (step n)) % p = 0) :
    step (step (step (step n))) % p ≠ 4 := by
  intro h4'
  obtain ⟨hs2, h5n, hq5, hq2⟩ := zero_four_two hp h h0 h4
  have hInv3 : Inv (step (step (step n))) := step_inv (step_inv (step_inv h))
  have hp5' := zero_four_lpf hp hInv3 h0' h4'
  have h5c3 := mod_five_of_lpf hInv3.1 hp5'
  exact seven_arith n (step (step n)) (lpf (step (step n))) (step (step (step n)))
    hs2 rfl h5n hq5 hq2 h5c3

/-- Proposition 7c (proved-lean): for every m ≥ 7 the window (0, 4, 6, 0, 4) mod m never
occurs on the orbit. Stated as: c k ≡ 0, c (k+1) ≡ 4 and c (k+3) ≡ 0 (mod m) imply
c (k+4) ≢ 4 (mod m). -/
theorem window_excluded (p k : Nat) (hp : 7 ≤ p) (hk : 1 ≤ k) (h0 : c k % p = 0)
    (h4 : c (k + 1) % p = 4) (h0' : c (k + 3) % p = 0) : c (k + 4) % p ≠ 4 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact window_step hp (s_inv j) h0 h4 h0'

/-- The middle residue is forced: for m ≥ 7, c k ≡ 0 and c (k+1) ≡ 4 (mod m) imply
c (k+2) ≡ 6 (mod m). -/
theorem window_forced (p k : Nat) (hp : 7 ≤ p) (hk : 1 ≤ k) (h0 : c k % p = 0)
    (h4 : c (k + 1) % p = 4) : c (k + 2) % p = 6 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h0s : s j % p = 0 := h0
  have h4s : step (s j) % p = 4 := h4
  obtain ⟨hs2, _, _, _⟩ := zero_four_two hp (s_inv j) h0s h4s
  show step (step (s j)) % p = 6
  rw [hs2, mod_add_of_zero h0s, Nat.mod_eq_of_lt (show 6 < p by omega)]

/-- Proposition 7b is the case m = 7. -/
example (k : Nat) (hk : 1 ≤ k) (h0 : c k % 7 = 0) (h4 : c (k + 1) % 7 = 4)
    (h0' : c (k + 3) % 7 = 0) : c (k + 4) % 7 ≠ 4 :=
  window_excluded 7 k (by decide) hk h0 h4 h0'

end RowlandMod15
