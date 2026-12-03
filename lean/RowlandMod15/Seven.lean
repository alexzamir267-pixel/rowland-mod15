import RowlandMod15.Basic

/-!
# T-0028: a four-step exclusion modulo 7

On the orbit, the residues mod 7 never run 0, 4, 6, 0, 4 on five consecutive states.
Every edge of this window lies in E(7) and in E(21); the exclusion needs the residues
mod 3, 5 and 7 together (modulus 105), over four steps.
-/

namespace RowlandMod15

/-- If n is admissible, 7 ∣ n and step n ≡ 4 (mod 7), then lpf n = 5. -/
theorem seven_zero_four {n : Nat} (h : Inv n) (h0 : n % 7 = 0) (h4 : step n % 7 = 4) :
    lpf n = 5 := by
  obtain ⟨h5, hodd, _⟩ := h
  have hn2 : 2 ≤ n := by omega
  obtain ⟨_, hp2, hmin⟩ := lpf_spec n hn2
  have hle := hmin 7 (by decide) (Nat.dvd_of_mod_eq_zero h0)
  have ho := lpf_odd hn2 hodd
  have h4' : (n + lpf n - 1) % 7 = 4 := h4
  -- lpf n is odd and between 3 and 7; only 5 gives step n ≡ 4 (mod 7)
  omega

/-- Two steps after 0 → 4 (mod 7): lpf n = 5, so step² n = n + 6, 5 ∣ n, and the least
prime factor of step² n is prime to 5. -/
theorem seven_two {n : Nat} (h : Inv n) (h0 : n % 7 = 0) (h4 : step n % 7 = 4) :
    step (step n) = n + 6 ∧ n % 5 = 0 ∧ lpf (step (step n)) % 5 ≠ 0 ∧
      2 ≤ lpf (step (step n)) := by
  have hp5 := seven_zero_four h h0 h4
  obtain ⟨h5, hodd, h3⟩ := h
  have hn2 : 2 ≤ n := by omega
  have h5n : n % 5 = 0 := by
    have hd := (lpf_spec n hn2).1
    rw [hp5] at hd
    exact Nat.mod_eq_zero_of_dvd hd
  -- 3 ∤ n, else lpf n = 3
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

/-- If lpf m = 5 then 5 ∣ m. -/
theorem mod_five_of_lpf {m : Nat} (hm : 5 ≤ m) (hp : lpf m = 5) : m % 5 = 0 := by
  have hd := (lpf_spec m (Nat.le_trans (by decide) hm)).1
  rw [hp] at hd
  exact Nat.mod_eq_zero_of_dvd hd

/-- The arithmetic contradiction at the end of the exclusion. -/
theorem seven_arith (n a q b : Nat) (ha : a = n + 6) (hb : b = a + q - 1) (h5n : n % 5 = 0)
    (hq : q % 5 ≠ 0) (hq2 : 2 ≤ q) (hb5 : b % 5 = 0) : False := by
  omega

/-- One-trajectory form of the exclusion: for admissible n, the residues mod 7 of
n, step n, step² n, step³ n, step⁴ n are never 0, 4, 6, 0, 4. -/
theorem exclusion7_step {n : Nat} (h : Inv n) (h0 : n % 7 = 0) (h4 : step n % 7 = 4)
    (h0' : step (step (step n)) % 7 = 0) :
    step (step (step (step n))) % 7 ≠ 4 := by
  intro h4'
  obtain ⟨hs2, h5n, hq5, hq2⟩ := seven_two h h0 h4
  have hInv3 : Inv (step (step (step n))) := step_inv (step_inv (step_inv h))
  -- 0 → 4 (mod 7) at c3 forces lpf c3 = 5, so 5 ∣ c3; but c3 ≡ lpf c2 ≢ 0 (mod 5)
  have hp5' := seven_zero_four hInv3 h0' h4'
  have h5c3 := mod_five_of_lpf hInv3.1 hp5'
  exact seven_arith n (step (step n)) (lpf (step (step n))) (step (step (step n)))
    hs2 rfl h5n hq5 hq2 h5c3

/-- Proposition 7b (proved-lean): the window (0, 4, 6, 0, 4) mod 7 never occurs on the orbit.
Stated as: c k ≡ 0, c (k+1) ≡ 4 and c (k+3) ≡ 0 (mod 7) imply c (k+4) ≢ 4 (mod 7). -/
theorem prop7b (k : Nat) (hk : 1 ≤ k) (h0 : c k % 7 = 0) (h4 : c (k + 1) % 7 = 4)
    (h0' : c (k + 3) % 7 = 0) : c (k + 4) % 7 ≠ 4 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact exclusion7_step (s_inv j) h0 h4 h0'

/-- The middle residue is forced: c k ≡ 0 and c (k+1) ≡ 4 (mod 7) imply c (k+2) ≡ 6. -/
theorem seven_forced (k : Nat) (hk : 1 ≤ k) (h0 : c k % 7 = 0) (h4 : c (k + 1) % 7 = 4) :
    c (k + 2) % 7 = 6 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := s_inv j
  have hp5 := seven_zero_four h h0 h4
  have h4' : step (s j) % 7 = 4 := h4
  obtain ⟨h5, hodd, h3⟩ := h
  have hn2 : 2 ≤ s j := by omega
  have hn3 : s j % 3 = 2 := by
    rcases h3 with h3 | h3
    · have := lpf_eq_three hn2 hodd h3; omega
    · exact h3
  have hs1 : step (s j) = s j + 4 := by
    show s j + lpf (s j) - 1 = s j + 4
    omega
  have hq3 : lpf (step (s j)) = 3 :=
    lpf_eq_three (by omega) (by omega) (by omega)
  show (step (s j) + lpf (step (s j)) - 1) % 7 = 6
  omega

end RowlandMod15
