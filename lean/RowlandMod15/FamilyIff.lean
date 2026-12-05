import RowlandMod15.FamilyMem

/-!
# T-0069: the necessity halves of claims 25 and 30 of `admissible/NOTE.md`

Together with the sufficiency halves `family_a_mem`, `family_g_mem` (T-0067) and the
projection results `family_a_proj`, `family_g_proj` (T-0060, T-0064), both criteria of
Proposition 7f become equivalences, for every odd M with m ∣ M and 3 ∣ M:

* `family_a_iff` (claim 30): for p prime, p >= 5, p % 3 = 2, m >= p + 2 and gcd (a, m) >= 2,
  h_{p,a}(m) = (a, a + p - 1, a + p + 1, a, a + p - 1) mod m lies in P_4^M(m) iff
  (3 ∣ m → a % 3 = 2), p < lpf (gcd (a, m)), gcd (a + p + 1, m) = 1 and p ∤ M;
* `family_g_iff` (claim 25): for p prime, p >= 5, p % 3 = 1, m >= p + 2, 3 ∣ m and
  gcd (a, m) >= 2, g_{p,a}(m) = (a, a + p - 1, a - 2, a, a + p - 1) mod m lies in P_4^M(m) iff
  a % 3 = 2, p < lpf (gcd (a, m)), gcd (a + p - 1, m) = 1 and p ∤ M;
* `family_a_iff_lcm`, `family_g_iff_lcm`: the same at M = lcm 15 m for odd m.

The necessity arguments use one lemma, `step_small`: from a vertex r ≡ x (mod m) with
gcd (x, m) >= 2 every edge of E(M) (M odd, m ∣ M) is a step by an odd q <= lpf (gcd (x, m)),
and r % 3 ≠ 1 when 3 ∣ M.

* First step (`first_small`): if lpf (gcd (a, m)) < p, the step from a to a + p - 1 (mod m)
  would need q ≡ p (mod m) with 2 <= q < p < m.
* Third step of h (`step_neg_p`, `class_neg_p`): if gcd (a + p + 1, m) >= 2, the step from a + p + 1 to a
  (mod m) needs m ∣ p + q with q <= m, so q = m - p, which is even (m and p odd).
* Second step of g: the same with gcd (a + p - 1, m) >= 2 and the step a + p - 1 → a - 2.
* 3 ∣ m and a % 3 ≠ 2: a vertex ≡ 1 (mod 3) has no successor, and a % 3 = 0 gives
  lpf (gcd (a, m)) = 3 < p.

Negative control: `checks/WrongFamilyIff.lean` (drops the condition gcd (a + p + 1, m) = 1
from the right side and applies the statement to h_{11,13}(65) at M = 195) must fail.
-/

namespace RowlandMod15

/-- A prime p >= 3 is odd. -/
theorem odd_of_isPrimeB {p : Nat} (hprime : isPrimeB p = true) (hp3 : 3 ≤ p) : p % 2 = 1 := by
  obtain ⟨_, hlp⟩ := isPrimeB_lpf hprime
  apply Classical.byContradiction
  intro h
  have h2 := (lpf_spec p (by omega)).2.2 2 (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
  omega

/-- Every edge of E(M) (M odd, m ∣ M) from a vertex r ≡ x (mod m) with gcd (x, m) >= 2 is a
step by an odd q with 2 <= q <= lpf (gcd (x, m)); moreover r % 3 ≠ 1 when 3 ∣ M. -/
theorem step_small {M m x r t : Nat} (hmM : m ∣ M) (hodd : M % 2 = 1) (hg2 : 2 ≤ Nat.gcd x m)
    (he : (r, t) ∈ E M) (h0 : r % m = x % m) :
    (M % 3 = 0 → r % 3 ≠ 1) ∧ ∃ q, 2 ≤ q ∧ q % 2 = 1 ∧ q ≤ lpf (Nat.gcd x m) ∧
      t % m = (x + (q - 1)) % m := by
  obtain ⟨hrM, ht⟩ := mem_E_inv he
  have hMpos : 0 < M := by omega
  have hdG : Nat.gcd x m ∣ Nat.gcd r M :=
    Nat.dvd_gcd (gcd_dvd_of_mod_eq h0) (Nat.dvd_trans (Nat.gcd_dvd_right x m) hmM)
  have hGpos : 0 < Nat.gcd r M := Nat.gcd_pos_of_pos_right _ hMpos
  have hGge : Nat.gcd x m ≤ Nat.gcd r M := Nat.le_of_dvd hGpos hdG
  have hG2 : 2 ≤ Nat.gcd r M := by omega
  obtain ⟨hA, q, hq, hqc, rfl⟩ := succ_shared ht (by omega)
  obtain ⟨hQd, hQ2, hQmin⟩ := lpf_spec _ hG2
  obtain ⟨hld, hl2, _⟩ := lpf_spec _ hg2
  have hQl : lpf (Nat.gcd r M) ≤ lpf (Nat.gcd x m) := hQmin _ hl2 (Nat.dvd_trans hld hdG)
  have hQodd : lpf (Nat.gcd r M) % 2 = 1 :=
    odd_of_dvd_odd hodd (Nat.dvd_trans hQd (Nat.gcd_dvd_right _ _))
  refine ⟨fun h3 h1 => hA ⟨h3, h1⟩, q, ?_, ?_, by omega, ?_⟩
  · rcases hqc with h | h <;> omega
  · rcases hqc with h | ⟨h3, hpr, _⟩
    · rw [h]; exact hQodd
    · exact odd_of_isPrimeB hpr h3
  · have hq2 : 1 ≤ q := by rcases hqc with h | h <;> omega
    rw [Nat.mod_mod_of_dvd _ hmM]
    have e : r + q + M - 1 = (r + (q - 1)) + M := by omega
    rw [e, add_dvd_mod _ hmM, add_mod_congr _ h0]

/-- First step: if lpf (gcd (x, m)) < p <= m - 2, no edge goes from x to x + p - 1 (mod m). -/
theorem first_small {M m x p r t : Nat} (hmM : m ∣ M) (hodd : M % 2 = 1)
    (hg2 : 2 ≤ Nat.gcd x m) (hm : p + 2 ≤ m) (hlpf : lpf (Nat.gcd x m) < p)
    (he : (r, t) ∈ E M) (h0 : r % m = x % m) (h1 : t % m = (x + p - 1) % m) : False := by
  obtain ⟨_, q, hq2, _, hqle, hqt⟩ := step_small hmM hodd hg2 he h0
  rw [hqt] at h1
  have e1 : (x + (q - 1)) % m = (x % m + (q - 1)) % m := add_mod_left_mod _ _ _
  have e2 : (x + p - 1) % m = (x % m + (p - 1)) % m := by
    have e : x + p - 1 = x + (p - 1) := by omega
    rw [e, add_mod_left_mod]
  rw [e1, e2] at h1
  have := mod_cancel_small (Nat.mod_lt _ (by omega)) (by omega) (by omega) h1
  omega

/-- For m and p odd with p + 2 <= m, no odd q with 2 <= q <= m has m ∣ p + q: that would force
q = m - p, which is even. -/
theorem class_neg_p {m p q : Nat} (hm : p + 2 ≤ m) (hmodd : m % 2 = 1) (hpodd : p % 2 = 1)
    (hq2 : 2 ≤ q) (hqodd : q % 2 = 1) (hqm : q ≤ m) (hd : m ∣ p + q) : False := by
  obtain ⟨k, hk⟩ := hd
  rcases k with _ | _ | k
  · omega
  · omega
  · simp only [Nat.mul_add, Nat.mul_one] at hk
    omega

/-- Third step of h (and second step of g): for M odd, m ∣ M, p odd with p + 2 <= m and
gcd (x, m) >= 2, there is no edge of E(M) from r ≡ x (mod m) to a vertex t with
t + p + 1 ≡ x (mod m). -/
theorem step_neg_p {M m x p r t : Nat} (hmM : m ∣ M) (hodd : M % 2 = 1)
    (hg2 : 2 ≤ Nat.gcd x m) (hm : p + 2 ≤ m) (hpodd : p % 2 = 1)
    (he : (r, t) ∈ E M) (h0 : r % m = x % m) (h1 : (t + p + 1) % m = x % m) : False := by
  obtain ⟨_, q, hq2, hqodd, hqle, hqt⟩ := step_small hmM hodd hg2 he h0
  have hMpos : 0 < M := by omega
  have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hmM hMpos
  have hmodd : m % 2 = 1 := odd_of_dvd_odd hodd hmM
  have hqm : q ≤ m := by
    have h1' := (lpf_spec _ hg2).2.2 _ hg2 (Nat.dvd_refl _)
    have h2' := Nat.le_of_dvd hmpos (Nat.gcd_dvd_right x m)
    omega
  -- t + p + 1 ≡ x + (q - 1) + p + 1 = x + (p + q) ≡ x (mod m)
  have h2 : (x + (p + q)) % m = x % m := by
    have e : x + (p + q) = (x + (q - 1)) + p + 1 := by omega
    rw [e, add_mod_congr 1 (add_mod_congr p hqt.symm)]
    exact h1
  have hd : m ∣ p + q := by
    have := Nat.sub_mod_eq_zero_of_mod_eq h2
    rw [show x + (p + q) - x = p + q by omega] at this
    exact Nat.dvd_of_mod_eq_zero this
  exact class_neg_p hm hmodd hpodd hq2 hqodd hqm hd

/-- If 3 ∣ m, 3 ∣ M and a % 3 = 0, then lpf (gcd (a, m)) = 3 (M odd, m ∣ M). -/
theorem lpf_gcd_three {M m a : Nat} (hmM : m ∣ M) (hodd : M % 2 = 1) (h3m : 3 ∣ m)
    (ha : a % 3 = 0) : lpf (Nat.gcd a m) = 3 := by
  have hMpos : 0 < M := by omega
  have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hmM hMpos
  have h3g : 3 ∣ Nat.gcd a m := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha) h3m
  have hgpos : 0 < Nat.gcd a m := Nat.gcd_pos_of_pos_right _ hmpos
  exact lpf_eq_three (Nat.le_trans (by decide) (Nat.le_of_dvd hgpos h3g))
    (odd_of_dvd_odd (odd_of_dvd_odd hodd hmM) (Nat.gcd_dvd_right a m))
    (Nat.mod_eq_zero_of_dvd h3g)

/-- When 3 ∣ m and 5 <= p <= m - 2, the first step from a to a + p - 1 (mod m) forces
a % 3 = 2 (M odd, m ∣ M, gcd (a, m) >= 2). -/
theorem first_three {M m a p r t : Nat} (hmM : m ∣ M) (hodd : M % 2 = 1) (h3m : 3 ∣ m)
    (hg2 : 2 ≤ Nat.gcd a m) (hp5 : 5 ≤ p) (hm : p + 2 ≤ m)
    (he : (r, t) ∈ E M) (h0 : r % m = a % m) (h1 : t % m = (a + p - 1) % m) : a % 3 = 2 := by
  have h3M : M % 3 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h3m hmM)
  have hr3 : r % 3 = a % 3 := by
    rw [← Nat.mod_mod_of_dvd r h3m, h0, Nat.mod_mod_of_dvd _ h3m]
  have hn1 := (step_small hmM hodd hg2 he h0).1 h3M
  have : a % 3 ≠ 0 := by
    intro ha
    exact first_small hmM hodd hg2 hm (by rw [lpf_gcd_three hmM hodd h3m ha]; omega) he h0 h1
  omega

/-- Claim 30 (proved-lean, both directions): for p prime, p >= 5, p % 3 = 2, m >= p + 2,
gcd (a, m) >= 2, and M odd with m ∣ M and 3 ∣ M, the window
h_{p,a}(m) = (a, a + p - 1, a + p + 1, a, a + p - 1) mod m lies in P_4^M(m) if and only if
(3 ∣ m → a % 3 = 2), p < lpf (gcd (a, m)), gcd (a + p + 1, m) = 1 and p ∤ M. -/
theorem family_a_iff (p m M a : Nat) (hprime : isPrimeB p = true) (hp5 : 5 ≤ p)
    (hp3 : p % 3 = 2) (hm : p + 2 ≤ m) (hmM : m ∣ M) (h3M : 3 ∣ M) (hodd : M % 2 = 1)
    (hg2 : 2 ≤ Nat.gcd a m) :
    [a % m, (a + p - 1) % m, (a + p + 1) % m, a % m, (a + p - 1) % m] ∈
        (walksAux (E M) 3).map (fun w => w.map (· % m)) ↔
      ((m % 3 = 0 → a % 3 = 2) ∧ p < lpf (Nat.gcd a m) ∧ Nat.gcd (a + p + 1) m = 1 ∧
        M % p ≠ 0) := by
  constructor
  · intro hw
    have hpM : M % p ≠ 0 := by
      intro h
      have h3p : Nat.gcd 3 p = 1 :=
        coprime_of_prime (by decide) (by decide) (fun h => by
          have := Nat.mod_eq_zero_of_dvd h; omega)
      exact family_a_proj p m M a hp5 hp3 hm hmM
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd h3p h3M (Nat.dvd_of_mod_eq_zero h)) hodd
        (by omega) hw
    obtain ⟨w, hw', hred⟩ := List.mem_map.mp hw
    obtain ⟨r0, r1, r2, r3, r4, rfl, e01, _, e23, _⟩ := walk4_inv hw'
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at hred
    obtain ⟨h0, h1, h2, h3, _⟩ := hred
    have hpodd := odd_of_isPrimeB hprime (by omega)
    refine ⟨fun hm3 => first_three hmM hodd (Nat.dvd_of_mod_eq_zero hm3) hg2 hp5 hm e01 h0 h1,
      ?_, ?_, hpM⟩
    · apply Classical.byContradiction
      intro hn
      rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hn) with h | h
      · exact first_small hmM hodd hg2 hm h e01 h0 h1
      · have hpm : p ∣ m := Nat.dvd_trans (h ▸ (lpf_spec _ hg2).1) (Nat.gcd_dvd_right a m)
        exact hpM (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hpm hmM))
    · apply Classical.byContradiction
      intro hn
      have hmpos : 0 < m := by omega
      have hgpos : 0 < Nat.gcd (a + p + 1) m := Nat.gcd_pos_of_pos_right _ hmpos
      -- r3 ≡ a, and a + p + 1 ≡ r2 (mod m)
      refine step_neg_p hmM hodd (x := a + p + 1) (by omega) hm hpodd e23 h2 ?_
      rw [add_mod_congr 1 (add_mod_congr p h3)]
  · rintro ⟨ha3, hlpf, hcop, hpM⟩
    exact family_a_mem p m M a hprime hp5 hp3 hmM h3M hodd hpM ha3 hg2 hlpf hcop

/-- Claim 25 (proved-lean, both directions): for p prime, p >= 5, p % 3 = 1, m >= p + 2 with
3 ∣ m, gcd (a, m) >= 2, and M odd with m ∣ M, the window
g_{p,a}(m) = (a, a + p - 1, a - 2, a, a + p - 1) mod m lies in P_4^M(m) if and only if
a % 3 = 2, p < lpf (gcd (a, m)), gcd (a + p - 1, m) = 1 and p ∤ M. -/
theorem family_g_iff (p m M a : Nat) (hprime : isPrimeB p = true) (hp5 : 5 ≤ p)
    (hp3 : p % 3 = 1) (hm : p + 2 ≤ m) (h3m : 3 ∣ m) (hmM : m ∣ M) (hodd : M % 2 = 1)
    (hg2 : 2 ≤ Nat.gcd a m) :
    [a % m, (a + p - 1) % m, (a + m - 2) % m, a % m, (a + p - 1) % m] ∈
        (walksAux (E M) 3).map (fun w => w.map (· % m)) ↔
      (a % 3 = 2 ∧ p < lpf (Nat.gcd a m) ∧ Nat.gcd (a + p - 1) m = 1 ∧ M % p ≠ 0) := by
  constructor
  · intro hw
    have hpM : M % p ≠ 0 := fun h =>
      family_g_proj p m M a hp5 hm h3m hmM (Nat.dvd_of_mod_eq_zero h) hodd (by omega) hw
    obtain ⟨w, hw', hred⟩ := List.mem_map.mp hw
    obtain ⟨r0, r1, r2, r3, r4, rfl, e01, e12, _, _⟩ := walk4_inv hw'
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at hred
    obtain ⟨h0, h1, h2, _⟩ := hred
    have hpodd := odd_of_isPrimeB hprime (by omega)
    refine ⟨first_three hmM hodd h3m hg2 hp5 hm e01 h0 h1, ?_, ?_, hpM⟩
    · apply Classical.byContradiction
      intro hn
      rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hn) with h | h
      · exact first_small hmM hodd hg2 hm h e01 h0 h1
      · have hpm : p ∣ m := Nat.dvd_trans (h ▸ (lpf_spec _ hg2).1) (Nat.gcd_dvd_right a m)
        exact hpM (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hpm hmM))
    · apply Classical.byContradiction
      intro hn
      have hmpos : 0 < m := by omega
      have hgpos : 0 < Nat.gcd (a + p - 1) m := Nat.gcd_pos_of_pos_right _ hmpos
      -- r2 ≡ a - 2, and (a - 2) + p + 1 ≡ a + p - 1 ≡ r1 (mod m)
      refine step_neg_p hmM hodd (x := a + p - 1) (by omega) hm hpodd e12 h1 ?_
      rw [add_mod_congr 1 (add_mod_congr p h2)]
      have e : a + m - 2 + p + 1 = (a + p - 1) + m := by omega
      rw [e, add_dvd_mod _ (Nat.dvd_refl m)]
  · rintro ⟨ha3, hlpf, hcop, hpM⟩
    exact family_g_mem p m M a hprime (by omega) hmM h3m hodd hpM ha3 hg2 hlpf hcop

/-- Claim 30 at M0 = lcm(15, m) for odd m (proved-lean, both directions). -/
theorem family_a_iff_lcm (p m a : Nat) (hprime : isPrimeB p = true) (hp5 : 5 ≤ p)
    (hp3 : p % 3 = 2) (hm : p + 2 ≤ m) (hmodd : m % 2 = 1) (hg2 : 2 ≤ Nat.gcd a m) :
    [a % m, (a + p - 1) % m, (a + p + 1) % m, a % m, (a + p - 1) % m] ∈
        (walksAux (E (Nat.lcm 15 m)) 3).map (fun w => w.map (· % m)) ↔
      ((m % 3 = 0 → a % 3 = 2) ∧ p < lpf (Nat.gcd a m) ∧ Nat.gcd (a + p + 1) m = 1 ∧
        Nat.lcm 15 m % p ≠ 0) :=
  family_a_iff p m (Nat.lcm 15 m) a hprime hp5 hp3 hm (Nat.dvd_lcm_right 15 m)
    (Nat.dvd_trans (by decide) (Nat.dvd_lcm_left 15 m)) (lcm15_odd hmodd) hg2

/-- Claim 25 at M0 = lcm(15, m) for odd m (proved-lean, both directions). -/
theorem family_g_iff_lcm (p m a : Nat) (hprime : isPrimeB p = true) (hp5 : 5 ≤ p)
    (hp3 : p % 3 = 1) (hm : p + 2 ≤ m) (h3m : 3 ∣ m) (hmodd : m % 2 = 1)
    (hg2 : 2 ≤ Nat.gcd a m) :
    [a % m, (a + p - 1) % m, (a + m - 2) % m, a % m, (a + p - 1) % m] ∈
        (walksAux (E (Nat.lcm 15 m)) 3).map (fun w => w.map (· % m)) ↔
      (a % 3 = 2 ∧ p < lpf (Nat.gcd a m) ∧ Nat.gcd (a + p - 1) m = 1 ∧
        Nat.lcm 15 m % p ≠ 0) :=
  family_g_iff p m (Nat.lcm 15 m) a hprime hp5 hp3 hm h3m (Nat.dvd_lcm_right 15 m)
    (lcm15_odd hmodd) hg2

/-- h_{11,13}(65) is not in P_4^195(65): 5 divides gcd (13 + 11 + 1, 65) = 5. -/
example : [13 % 65, (13 + 11 - 1) % 65, (13 + 11 + 1) % 65, 13 % 65, (13 + 11 - 1) % 65] ∉
    (walksAux (E 195) 3).map (fun w => w.map (· % 65)) := fun hw =>
  absurd ((family_a_iff 11 65 195 13 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).mp hw).2.2.1 (by decide)

/-- g_{7,104}(195) is not in P_4^195(195), although 7 ∤ 195, 104 % 3 = 2 and
lpf (gcd (104, 195)) = 13 > 7: 5 divides gcd (104 + 7 - 1, 195) = 5. -/
example : [104 % 195, (104 + 7 - 1) % 195, (104 + 195 - 2) % 195, 104 % 195,
    (104 + 7 - 1) % 195] ∉ (walksAux (E 195) 3).map (fun w => w.map (· % 195)) := fun hw =>
  absurd ((family_g_iff 7 195 195 104 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).mp hw).2.2.1 (by decide)

end RowlandMod15
