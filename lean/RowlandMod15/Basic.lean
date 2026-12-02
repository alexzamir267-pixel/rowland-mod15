/-
T-0008: orbit invariants (Lemma 1 of paper/residue-windows.md) and the (5, 2)
exclusion (Theorem 7), checked by the Lean kernel.

Core Lean only (no Mathlib): `lpf` is defined here as a bounded search for the
least divisor d >= 2, and `lpf_spec` proves the three facts every argument uses:
for n >= 2, lpf n divides n, lpf n >= 2, and lpf n <= d for every divisor d >= 2.
These three facts characterise Mathlib's `Nat.minFac` on n >= 2.
-/
namespace RowlandMod15

/-- Least d in [k, k + fuel] with d ∣ n; returns n when the search runs out. -/
def lpfAux (n : Nat) : Nat → Nat → Nat
  | _, 0 => n
  | k, fuel + 1 => if n % k = 0 then k else lpfAux n (k + 1) fuel

/-- Least prime factor (least divisor d >= 2) of n, for n >= 2. -/
def lpf (n : Nat) : Nat := lpfAux n 2 n

theorem lpfAux_spec (n : Nat) (hn : 2 ≤ n) :
    ∀ fuel k, 2 ≤ k → n ≤ k + fuel → (∀ d, 2 ≤ d → d < k → ¬ d ∣ n) →
      lpfAux n k fuel ∣ n ∧ 2 ≤ lpfAux n k fuel ∧
        ∀ d, 2 ≤ d → d ∣ n → lpfAux n k fuel ≤ d := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk hkn hlow
    refine ⟨Nat.dvd_refl n, hn, ?_⟩
    intro d hd hdn
    have : ¬ d < k := fun h => hlow d hd h hdn
    simp only [lpfAux]
    omega
  | succ fuel ih =>
    intro k hk hkn hlow
    simp only [lpfAux]
    split
    · rename_i hmod
      refine ⟨Nat.dvd_of_mod_eq_zero hmod, hk, ?_⟩
      intro d hd hdn
      have : ¬ d < k := fun h => hlow d hd h hdn
      omega
    · rename_i hmod
      apply ih (k + 1) (by omega) (by omega)
      intro d hd hdk hdn
      by_cases h : d < k
      · exact hlow d hd h hdn
      · have hdk' : d = k := by omega
        subst hdk'
        exact hmod (Nat.mod_eq_zero_of_dvd hdn)

theorem lpf_spec (n : Nat) (hn : 2 ≤ n) :
    lpf n ∣ n ∧ 2 ≤ lpf n ∧ ∀ d, 2 ≤ d → d ∣ n → lpf n ≤ d :=
  lpfAux_spec n hn n 2 (Nat.le_refl 2) (by omega) (fun d hd hdk => absurd hdk (by omega))

/-- One step of the Rowland shortcut orbit (OEIS A190894). -/
def step (c : Nat) : Nat := c + lpf c - 1

/-- Zero-indexed orbit: s 0 = 5. -/
def s : Nat → Nat
  | 0 => 5
  | k + 1 => step (s k)

/-- The orbit indexed as in the paper: c 1 = 5, c (k + 1) = step (c k) for k >= 1. -/
def c (k : Nat) : Nat := s (k - 1)

theorem c_one : c 1 = 5 := rfl

theorem c_succ (k : Nat) (hk : 1 ≤ k) : c (k + 1) = c k + lpf (c k) - 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rfl

/-- Sanity check against verify.py: the first twelve states. -/
example : (List.range 12).map s = [5, 9, 11, 21, 23, 45, 47, 93, 95, 99, 101, 201] := by
  decide

/-! ### Divisibility facts used below -/

theorem odd_of_dvd_odd {d n : Nat} (hn : n % 2 = 1) (h : d ∣ n) : d % 2 = 1 := by
  obtain ⟨e, rfl⟩ := h
  rw [Nat.mul_mod] at hn
  have hd : d % 2 < 2 := Nat.mod_lt _ (by decide)
  have he : e % 2 < 2 := Nat.mod_lt _ (by decide)
  rcases (by omega : d % 2 = 0 ∨ d % 2 = 1) with h0 | h1
  · rw [h0] at hn; simp at hn
  · exact h1

theorem lpf_odd {n : Nat} (hn2 : 2 ≤ n) (hodd : n % 2 = 1) : lpf n % 2 = 1 :=
  odd_of_dvd_odd hodd (lpf_spec n hn2).1

/-- If n is odd and 3 ∣ n then lpf n = 3. -/
theorem lpf_eq_three {n : Nat} (hn2 : 2 ≤ n) (hodd : n % 2 = 1) (h3 : n % 3 = 0) :
    lpf n = 3 := by
  obtain ⟨_, h2, hmin⟩ := lpf_spec n hn2
  have hle := hmin 3 (by decide) (Nat.dvd_of_mod_eq_zero h3)
  have ho := lpf_odd hn2 hodd
  omega

/-- If q ∤ n then q ∤ lpf n (lpf n divides n). -/
theorem lpf_mod_ne {n q : Nat} (hn2 : 2 ≤ n) (hq : n % q ≠ 0) : lpf n % q ≠ 0 := by
  intro h
  exact hq (Nat.mod_eq_zero_of_dvd
    (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h) (lpf_spec n hn2).1))

/-- If 3 ∤ n then 3 ∤ lpf n. -/
theorem lpf_mod_three {n : Nat} (hn2 : 2 ≤ n) (h3 : n % 3 ≠ 0) : lpf n % 3 ≠ 0 :=
  lpf_mod_ne hn2 h3

/-- If n is odd, 3 ∤ n and 5 ∣ n then lpf n = 5. -/
theorem lpf_eq_five {n : Nat} (hn2 : 2 ≤ n) (hodd : n % 2 = 1) (h3 : n % 3 ≠ 0)
    (h5 : n % 5 = 0) : lpf n = 5 := by
  obtain ⟨hdvd, h2, hmin⟩ := lpf_spec n hn2
  have hle := hmin 5 (by decide) (Nat.dvd_of_mod_eq_zero h5)
  have ho := lpf_odd hn2 hodd
  have h3' := lpf_mod_three hn2 h3
  omega

/-! ### Lemma 1: orbit invariants -/

/-- The invariant of Lemma 1, together with c >= 5. -/
def Inv (n : Nat) : Prop := 5 ≤ n ∧ n % 2 = 1 ∧ (n % 3 = 0 ∨ n % 3 = 2)

theorem step_inv {n : Nat} (h : Inv n) : Inv (step n) := by
  obtain ⟨h5, hodd, h3⟩ := h
  have hn2 : 2 ≤ n := by omega
  have hp2 := (lpf_spec n hn2).2.1
  have hpo := lpf_odd hn2 hodd
  unfold step
  refine ⟨by omega, by omega, ?_⟩
  rcases h3 with h0 | h2
  · rw [lpf_eq_three hn2 hodd h0]; omega
  · have := lpf_mod_three hn2 (by omega)
    omega

theorem s_inv (k : Nat) : Inv (s k) := by
  induction k with
  | zero => exact ⟨by decide, by decide, Or.inr (by decide)⟩
  | succ k ih => exact step_inv ih

/-- Lemma 1 (proved-lean): every state is odd and is 0 or 2 modulo 3. -/
theorem lemma1 (k : Nat) (_hk : 1 ≤ k) :
    c k % 2 = 1 ∧ (c k % 3 = 0 ∨ c k % 3 = 2) :=
  (s_inv (k - 1)).2

/-! ### Theorem 7: the (5, 2) exclusion -/

/-- One-step form: for any admissible n, residues 0 → 4 → r mod 5 force r = 1. -/
theorem exclusion_step {n : Nat} (h : Inv n) (h0 : n % 5 = 0) (h4 : step n % 5 = 4) :
    step (step n) % 5 = 1 := by
  obtain ⟨h5, hodd, h3⟩ := h
  have hn2 : 2 ≤ n := by omega
  -- 3 ∤ n: otherwise lpf n = 3 and step n ≡ 2 (mod 5)
  have hn3 : n % 3 = 2 := by
    rcases h3 with h3 | h3
    · exfalso
      unfold step at h4
      rw [lpf_eq_three hn2 hodd h3] at h4
      omega
    · exact h3
  have hp5 : lpf n = 5 := lpf_eq_five hn2 hodd (by omega) h0
  have hs : step n = n + 4 := by unfold step; rw [hp5]; omega
  -- step n is odd and divisible by 3, so its least prime factor is 3
  have hq3 : lpf (step n) = 3 :=
    lpf_eq_three (by omega) (by rw [hs]; omega) (by rw [hs]; omega)
  have hss : step (step n) = step n + 2 := by
    show step n + lpf (step n) - 1 = step n + 2
    rw [hq3]; omega
  rw [hss, hs]
  omega

/-- Theorem 7 (proved-lean): if c k ≡ 0 and c (k+1) ≡ 4 (mod 5) then c (k+2) ≡ 1 (mod 5). -/
theorem theorem7 (k : Nat) (hk : 1 ≤ k) (h0 : c k % 5 = 0) (h4 : c (k + 1) % 5 = 4) :
    c (k + 2) % 5 = 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact exclusion_step (s_inv j) h0 h4

end RowlandMod15
