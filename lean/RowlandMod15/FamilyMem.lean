import RowlandMod15.FamilyConverse
import RowlandMod15.FamilyG

/-!
# T-0067: the sufficiency halves of claims 25 and 30 of `admissible/NOTE.md`

Both windows of Proposition 7f lie in P_4^M(m) under the conditions of claims 25 and 30, for
every odd M with m ∣ M and 3 ∣ M and p ∤ M (in particular for M = lcm(15, m)):

* `family_a_mem` (claim 30, "if"): h_{p,a}(m) = (a, a + p - 1, a + p + 1, a, a + p - 1) mod m;
* `family_g_mem` (claim 25, "if"): g_{p,a}(m) = (a, a + p - 1, a - 2, a, a + p - 1) mod m;
* `family_a_mem_lcm`, `family_g_mem_lcm`: the same at M = lcm 15 m for odd m.

The walk is a closed cycle through one vertex r0 (simpler than the two-vertex walk of
claim 31, which chooses r3 separately): split M = A B with A the m-part of M and B prime to m
(`split`), and take r0 ≡ a (mod A) by the Chinese remainder theorem (`crt_gen`) with
r0 ≡ -1 (mod B) for h and r0 ≡ 1 (mod B) for g. For h the walk is
r0 → r0 + p - 1 → r0 + p + 1 → r0 → r0 + p - 1 (steps by p, by 3, by the unit M - p, by p);
for g it is r0 → r0 + p - 1 → r0 - 2 → r0 → r0 + p - 1 (steps by p, by the unit M - p,
by 3, by p). Every prime of M dividing r0 divides m and a, hence exceeds p; a prime of B
divides neither r0 nor the unit vertex (it would divide 1 or p). The hypothesis that 5 ∣ M or
that the primes of M are those of 15 m is not needed, nor m >= p + 2.

Negative control: `checks/WrongFamilyMem.lean` (drops gcd (a + p + 1, m) = 1 and applies the
statement to h_{11,13}(65) at M = 195) must fail.
-/

namespace RowlandMod15

/-- Chinese remainder theorem for coprime A, B. -/
theorem crt_gen {A B : Nat} (hA : 0 < A) (hB : 0 < B) (hcop : Nat.gcd A B = 1) (x y : Nat) :
    ∃ r, r < A * B ∧ r % A = x % A ∧ r % B = y % B := by
  obtain ⟨s, t, h⟩ := bezout A B
  rw [hcop] at h
  have hM : (0 : Int) < ((A * B : Nat) : Int) := by
    have : 0 < A * B := Nat.mul_pos hA hB
    exact_mod_cast this
  obtain ⟨v, hv⟩ : ∃ v : Int, v = (x : Int) * ((B : Int) * t) + (y : Int) * ((A : Int) * s) :=
    ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : Int, z = v % ((A * B : Nat) : Int) := ⟨_, rfl⟩
  have hz0 : 0 ≤ z := hz ▸ Int.emod_nonneg _ (by omega)
  have hzM : z < ((A * B : Nat) : Int) := hz ▸ Int.emod_lt_of_pos _ hM
  have hvA : v = (x : Int) + (A : Int) * ((y : Int) * s - (x : Int) * s) := by
    rw [hv]; grind
  have hvB : v = (y : Int) + (B : Int) * ((x : Int) * t - (y : Int) * t) := by
    rw [hv]; grind
  have hAd : (A : Int) ∣ ((A * B : Nat) : Int) := ⟨(B : Int), by norm_cast⟩
  have hBd : (B : Int) ∣ ((A * B : Nat) : Int) := ⟨(A : Int), by rw [Int.mul_comm]; norm_cast⟩
  refine ⟨z.toNat, by omega, ?_, ?_⟩
  · have : ((z.toNat % A : Nat) : Int) = ((x % A : Nat) : Int) := by
      push_cast
      rw [Int.toNat_of_nonneg hz0, hz, Int.emod_emod_of_dvd _ hAd, hvA, Int.add_mul_emod_self_left]
    exact_mod_cast this
  · have : ((z.toNat % B : Nat) : Int) = ((y % B : Nat) : Int) := by
      push_cast
      rw [Int.toNat_of_nonneg hz0, hz, Int.emod_emod_of_dvd _ hBd, hvB, Int.add_mul_emod_self_left]
    exact_mod_cast this

/-- A divisor Q of m that divides x divides every y ≡ x (mod m). -/
theorem dvd_of_mod_m {Q m x y : Nat} (hQm : Q ∣ m) (h : x % m = y % m) (hx : Q ∣ x) : Q ∣ y := by
  apply Nat.dvd_of_mod_eq_zero
  rw [← Nat.mod_mod_of_dvd y hQm, ← h, Nat.mod_mod_of_dvd x hQm]
  exact Nat.mod_eq_zero_of_dvd hx

/-- Residues modulo a divisor d of A are those of x when r % A = x % A. -/
theorem mod_of_dvd_mod {r x A d : Nat} (hd : d ∣ A) (h : r % A = x % A) : r % d = x % d := by
  rw [← Nat.mod_mod_of_dvd r hd, h, Nat.mod_mod_of_dvd x hd]

/-- (x + c) % q = (y + c) % q when x % q = y % q. -/
theorem add_mod_congr {x y q : Nat} (c : Nat) (h : x % q = y % q) : (x + c) % q = (y + c) % q := by
  rw [Nat.add_mod, h, ← Nat.add_mod]

/-- The common set-up: M = A B with m ∣ A, B prime to m, every prime of A divides m, every
prime of M divides A or B, and for every y some r0 < M with r0 ≡ a (mod m) and
r0 ≡ y (mod d) for every d ∣ B. -/
theorem setup (m M a : Nat) (hMpos : 0 < M) (hmM : m ∣ M) :
    ∃ A B, M = A * B ∧ 0 < B ∧ (∀ q, 2 ≤ q → lpf q = q → q ∣ A → q ∣ m) ∧
      (∀ q, 2 ≤ q → lpf q = q → q ∣ M → q ∣ A ∨ q ∣ B) ∧
      ∀ y, ∃ r0, r0 < M ∧ r0 % m = a % m ∧ (∀ d, d ∣ B → r0 % d = y % d) := by
  obtain ⟨A, B, k, hAB, hcop, hBm, hAk⟩ := split m M hMpos
  have hApos : 0 < A := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.zero_mul] at hAB; omega)
  have hBpos : 0 < B := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at hAB; omega)
  have hmA : m ∣ A := Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm hBm) (hAB ▸ hmM)
  refine ⟨A, B, hAB, hBpos, ?_, ?_, ?_⟩
  · intro q hq2 hlq hqA
    exact prime_dvd_of_dvd_pow hq2 hlq (Nat.dvd_trans hqA hAk)
  · intro q hq2 hlq hqM
    by_cases hqB : q ∣ B
    · exact Or.inr hqB
    · exact Or.inl (Nat.Coprime.dvd_of_dvd_mul_right (coprime_of_prime hq2 hlq hqB)
        (hAB ▸ hqM))
  · intro y
    obtain ⟨r0, hr0, hrA, hrB⟩ := crt_gen hApos hBpos hcop a y
    exact ⟨r0, hAB ▸ hr0, mod_of_dvd_mod hmA hrA, fun d hd => mod_of_dvd_mod hd hrB⟩

/-- The step by p from a p-ready vertex: if r0 ≡ a (mod m), every prime of M dividing r0
divides m, and p < lpf (gcd a m) with gcd a m >= 2, then r0 → r0 + p - 1 is an edge of
E(M). -/
theorem step_p_edge {p m M a r0 : Nat} (hprime : isPrimeB p = true) (hp3le : 3 ≤ p)
    (hpM : M % p ≠ 0) (hmM : m ∣ M) (hMpos : 0 < M) (hr0M : r0 < M) (hr03 : r0 % 3 ≠ 1)
    (hg2 : 2 ≤ Nat.gcd a m) (hlpf : p < lpf (Nat.gcd a m)) (h0 : r0 % m = a % m)
    (hprimes : ∀ q, 2 ≤ q → lpf q = q → q ∣ M → q ∣ r0 → q ∣ m) :
    (r0, (r0 + p + M - 1) % M) ∈ E M := by
  apply mem_E_of_succs hr0M
  have hgr : Nat.gcd a m ∣ r0 := gcd_dvd_of_mod_eq h0
  have hgM : Nat.gcd a m ∣ M := Nat.dvd_trans (Nat.gcd_dvd_right a m) hmM
  have hG : Nat.gcd a m ≤ Nat.gcd r0 M :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hMpos) (Nat.dvd_gcd hgr hgM)
  have hG2 : 2 ≤ Nat.gcd r0 M := by omega
  obtain ⟨hQd, hQ2, _⟩ := lpf_spec _ hG2
  have hQlpf : lpf (lpf (Nat.gcd r0 M)) = lpf (Nat.gcd r0 M) := lpf_lpf hG2
  have hQM : lpf (Nat.gcd r0 M) ∣ M := Nat.dvd_trans hQd (Nat.gcd_dvd_right _ _)
  have hQr : lpf (Nat.gcd r0 M) ∣ r0 := Nat.dvd_trans hQd (Nat.gcd_dvd_left _ _)
  have hQm : lpf (Nat.gcd r0 M) ∣ m := hprimes _ hQ2 hQlpf hQM hQr
  have hQa : lpf (Nat.gcd r0 M) ∣ a := dvd_of_mod_m hQm h0 hQr
  have hle := (lpf_spec _ hg2).2.2 _ hQ2 (Nat.dvd_gcd hQa hQm)
  have hpQ : p < lpf (Nat.gcd r0 M) := by omega
  unfold succs
  have hA : ¬ (M % 3 = 0 ∧ r0 % 3 = 1) := by omega
  rw [if_neg hA, if_neg (by omega)]
  refine List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩, rfl⟩
  simp [hprime, hpM, hp3le]

/-- The forced step by 3 from a vertex divisible by 3 (M odd, 3 ∣ M). -/
theorem step_3_edge {M r : Nat} (hMpos : 0 < M) (hodd : M % 2 = 1) (h3M : 3 ∣ M) (hrM : r < M)
    (hr3 : r % 3 = 0) : (r, (r + 3 + M - 1) % M) ∈ E M := by
  apply mem_E_of_succs hrM
  have hG3 : 3 ∣ Nat.gcd r M := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hr3) h3M
  have hGpos : 0 < Nat.gcd r M := Nat.gcd_pos_of_pos_right _ hMpos
  have hG3le : 3 ≤ Nat.gcd r M := Nat.le_of_dvd hGpos hG3
  have hGodd : Nat.gcd r M % 2 = 1 := odd_of_dvd_odd hodd (Nat.gcd_dvd_right _ _)
  have hQ : lpf (Nat.gcd r M) = 3 := lpf_eq_three (by omega) hGodd (Nat.mod_eq_zero_of_dvd hG3)
  unfold succs
  have hA : ¬ (M % 3 = 0 ∧ r % 3 = 1) := by omega
  rw [if_neg hA, if_neg (by omega)]
  refine List.mem_map.mpr ⟨3, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩, rfl⟩
  simp [hQ]

/-- The unit step u = M - p from a unit vertex (p prime, p ∤ M). -/
theorem step_unit_edge {p M r : Nat} (hprime : isPrimeB p = true) (hpM : M % p ≠ 0)
    (hpltM : p < M) (hrM : r < M) (hr3 : r % 3 ≠ 1) (hcop : Nat.gcd r M = 1) :
    (r, (r + (M - p) + M - 1) % M) ∈ E M := by
  obtain ⟨hp2, _⟩ := isPrimeB_lpf hprime
  apply mem_E_of_succs hrM
  unfold succs
  have hA : ¬ (M % 3 = 0 ∧ r % 3 = 1) := by omega
  rw [if_neg hA, if_pos hcop]
  have hu : Nat.gcd (M - p) M = 1 := by
    have hd1 : Nat.gcd (M - p) M ∣ p := by
      have h1 := Nat.gcd_dvd_left (M - p) M
      have h2 := Nat.gcd_dvd_right (M - p) M
      have h2' : Nat.gcd (M - p) M ∣ (M - p) + p := by
        rwa [Nat.sub_add_cancel (by omega)]
      exact (Nat.dvd_add_right h1).mp h2'
    have hd2 : Nat.gcd (M - p) M ∣ Nat.gcd p M := Nat.dvd_gcd hd1 (Nat.gcd_dvd_right _ _)
    rw [gcd_prime_eq_one hprime hpM] at hd2
    exact Nat.dvd_one.mp hd2
  exact List.mem_map.mpr ⟨M - p, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
    by simp [hu]⟩, rfl⟩

/-- A vertex is prime to M when no prime of M divides it. -/
theorem coprime_of_no_prime {r M : Nat} (hMpos : 0 < M)
    (h : ∀ q, 2 ≤ q → lpf q = q → q ∣ M → q ∣ r → False) : Nat.gcd r M = 1 := by
  apply Classical.byContradiction
  intro hne
  have hGpos : 0 < Nat.gcd r M := Nat.gcd_pos_of_pos_right _ hMpos
  have hG2 : 2 ≤ Nat.gcd r M := by omega
  obtain ⟨hQd, hQ2, _⟩ := lpf_spec _ hG2
  exact h _ hQ2 (lpf_lpf hG2) (Nat.dvd_trans hQd (Nat.gcd_dvd_right _ _))
    (Nat.dvd_trans hQd (Nat.gcd_dvd_left _ _))

/-- A divisor q >= 2 of a prime p is p. -/
theorem eq_of_dvd_prime {p q : Nat} (hprime : isPrimeB p = true) (hq2 : 2 ≤ q) (h : q ∣ p) :
    q = p := by
  obtain ⟨hp2, hlp⟩ := isPrimeB_lpf hprime
  have hle := (lpf_spec p hp2).2.2 _ hq2 h
  have hge := Nat.le_of_dvd (by omega) h
  omega

/-- The successor r + c - 1 reduced mod M, modulo a divisor q of M. -/
theorem shift_modM {M q : Nat} (r c : Nat) (hq : q ∣ M) (hc : 1 ≤ c) :
    (r + c + M - 1) % M % q = (r + (c - 1)) % q := by
  rw [Nat.mod_mod_of_dvd _ hq]
  have e : r + c + M - 1 = (r + (c - 1)) + M := by omega
  rw [e, add_dvd_mod _ hq]

/-- p < M from p < lpf (gcd a m), m ∣ M. -/
theorem lt_of_lpf_gcd {p m M a : Nat} (hMpos : 0 < M) (hmM : m ∣ M) (hg2 : 2 ≤ Nat.gcd a m)
    (hlpf : p < lpf (Nat.gcd a m)) : p < M := by
  have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hmM hMpos
  have h1 := (lpf_spec _ hg2).2.2 _ hg2 (Nat.dvd_refl _)
  have h2 := Nat.le_of_dvd hmpos (Nat.gcd_dvd_right a m)
  have h3 := Nat.le_of_dvd hMpos hmM
  omega

/-- Claim 30, "if" (proved-lean): for p prime with 5 <= p and p % 3 = 2, M odd with
m ∣ M, 3 ∣ M and p ∤ M, and a with gcd (a, m) >= 2, p < lpf (gcd (a, m)),
gcd (a + p + 1, m) = 1 and a % 3 = 2 when 3 ∣ m, the window
(a, a + p - 1, a + p + 1, a, a + p - 1) mod m is the reduction of a walk with four edges in
E(M). -/
theorem family_a_mem (p m M a : Nat) (hprime : isPrimeB p = true) (hp5 : 5 ≤ p)
    (hp3 : p % 3 = 2) (hmM : m ∣ M) (h3M : 3 ∣ M) (hodd : M % 2 = 1) (hpM : M % p ≠ 0)
    (ha3 : m % 3 = 0 → a % 3 = 2) (hg2 : 2 ≤ Nat.gcd a m) (hlpf : p < lpf (Nat.gcd a m))
    (hcop : Nat.gcd (a + p + 1) m = 1) :
    [a % m, (a + p - 1) % m, (a + p + 1) % m, a % m, (a + p - 1) % m] ∈
      (walksAux (E M) 3).map (fun w => w.map (· % m)) := by
  have hMpos : 0 < M := by omega
  have hpltM : p < M := lt_of_lpf_gcd hMpos hmM hg2 hlpf
  obtain ⟨A, B, _, hBpos, hAm, hAorB, hcrt⟩ := setup m M a hMpos hmM
  obtain ⟨r0, hr0M, h0, hr0B⟩ := hcrt (B - 1)
  -- every divisor of B divides r0 + 1
  have hB1 : ∀ q, q ∣ B → q ∣ r0 + 1 := by
    intro q hq
    apply Nat.dvd_of_mod_eq_zero
    rw [add_mod_congr 1 (hr0B q hq), Nat.sub_add_cancel hBpos]
    exact Nat.mod_eq_zero_of_dvd hq
  -- r0 ≡ 2 (mod 3)
  have hr03 : r0 % 3 = 2 := by
    by_cases hm3 : m % 3 = 0
    · rw [mod_of_dvd_mod (Nat.dvd_of_mod_eq_zero hm3) h0]
      exact ha3 hm3
    · have h3B : 3 ∣ B := by
        rcases hAorB 3 (by decide) (by decide) h3M with h | h
        · exact absurd (Nat.mod_eq_zero_of_dvd (hAm 3 (by decide) (by decide) h)) hm3
        · exact h
      have := Nat.mod_eq_zero_of_dvd (hB1 3 h3B)
      omega
  -- the primes of M dividing r0 divide m
  have hprimes : ∀ q, 2 ≤ q → lpf q = q → q ∣ M → q ∣ r0 → q ∣ m := by
    intro q hq2 hlq hqM hqr
    rcases hAorB q hq2 hlq hqM with h | h
    · exact hAm q hq2 hlq h
    · have h1 : q ∣ 1 := (Nat.dvd_add_right hqr).mp (hB1 q h)
      have := Nat.le_of_dvd (by decide) h1
      omega
  -- edge r0 → r1, a step by p
  have e01 := step_p_edge hprime (by omega) hpM hmM hMpos hr0M (by omega) hg2 hlpf h0 hprimes
  obtain ⟨r1, hr1⟩ : ∃ r1, r1 = (r0 + p + M - 1) % M := ⟨_, rfl⟩
  rw [← hr1] at e01
  have hr1M : r1 < M := hr1 ▸ Nat.mod_lt _ hMpos
  have hr1q : ∀ q, q ∣ M → r1 % q = (r0 + (p - 1)) % q := by
    intro q hq
    rw [hr1]
    exact shift_modM r0 p hq (by omega)
  have hr13 : r1 % 3 = 0 := by
    rw [hr1q 3 h3M]; omega
  -- edge r1 → r2, the forced step by 3
  have e12 := step_3_edge hMpos hodd h3M hr1M hr13
  obtain ⟨r2, hr2⟩ : ∃ r2, r2 = (r1 + 3 + M - 1) % M := ⟨_, rfl⟩
  rw [← hr2] at e12
  have hr2M : r2 < M := hr2 ▸ Nat.mod_lt _ hMpos
  have hr2q : ∀ q, q ∣ M → r2 % q = (r0 + (p + 1)) % q := by
    intro q hq
    rw [hr2, shift_modM r1 3 hq (by omega), add_mod_congr _ (hr1q q hq)]
    have e : r0 + (p - 1) + (3 - 1) = r0 + (p + 1) := by omega
    rw [e]
  have hm2 : (r0 + (p + 1)) % m = (a + p + 1) % m := by
    rw [add_mod_congr _ h0, Nat.add_assoc]
  -- r2 is a unit mod M
  have hr2cop : Nat.gcd r2 M = 1 := by
    apply coprime_of_no_prime hMpos
    intro q hq2 hlq hqM hqr
    have hq' : q ∣ r0 + (p + 1) := by
      apply Nat.dvd_of_mod_eq_zero
      rw [← hr2q q hqM]
      exact Nat.mod_eq_zero_of_dvd hqr
    rcases hAorB q hq2 hlq hqM with h | h
    · have hqm := hAm q hq2 hlq h
      have hqa := dvd_of_mod_m hqm hm2 hq'
      have := Nat.le_of_dvd (by decide) (hcop ▸ Nat.dvd_gcd hqa hqm)
      omega
    · have e : r0 + (p + 1) = (r0 + 1) + p := by omega
      rw [e] at hq'
      have hqp : q ∣ p := (Nat.dvd_add_right (hB1 q h)).mp hq'
      have hqe := eq_of_dvd_prime hprime hq2 hqp
      exact hpM (Nat.mod_eq_zero_of_dvd (hqe ▸ hqM))
  have hr23 : r2 % 3 ≠ 1 := by
    rw [hr2q 3 h3M]; omega
  -- edge r2 → r0, the unit step u = M - p
  have e20 := step_unit_edge hprime hpM hpltM hr2M hr23 hr2cop
  have hT : (r2 + (M - p) + M - 1) % M = r0 := by
    have h1 := shift_modM r2 (M - p) (Nat.dvd_refl M) (by omega)
    rw [Nat.mod_mod] at h1
    rw [h1, add_mod_congr _ (hr2q M (Nat.dvd_refl M))]
    have e : r0 + (p + 1) + (M - p - 1) = r0 + M := by omega
    rw [e, add_dvd_mod _ (Nat.dvd_refl M), Nat.mod_eq_of_lt hr0M]
  rw [hT] at e20
  have hw := walk4_of_edges e01 e12 e20 e01
  refine List.mem_map.mpr ⟨_, hw, ?_⟩
  have h1m : r1 % m = (a + p - 1) % m := by
    rw [hr1q m hmM, add_mod_congr _ h0]
    have e : a + (p - 1) = a + p - 1 := by omega
    rw [e]
  have h2m : r2 % m = (a + p + 1) % m := by
    rw [hr2q m hmM]; exact hm2
  simp only [List.map_cons, List.map_nil, h0, h1m, h2m]

/-- Claim 25, "if" (proved-lean): for p prime with p % 3 = 1, M odd with m ∣ M and p ∤ M,
3 ∣ m, and a with a % 3 = 2, gcd (a, m) >= 2, p < lpf (gcd (a, m)) and
gcd (a + p - 1, m) = 1, the window g_{p,a}(m) = (a, a + p - 1, a - 2, a, a + p - 1) mod m
is the reduction of a walk with four edges in E(M). -/
theorem family_g_mem (p m M a : Nat) (hprime : isPrimeB p = true) (hp3 : p % 3 = 1)
    (hmM : m ∣ M) (h3m : 3 ∣ m) (hodd : M % 2 = 1) (hpM : M % p ≠ 0) (ha3 : a % 3 = 2)
    (hg2 : 2 ≤ Nat.gcd a m) (hlpf : p < lpf (Nat.gcd a m))
    (hcop : Nat.gcd (a + p - 1) m = 1) :
    [a % m, (a + p - 1) % m, (a + m - 2) % m, a % m, (a + p - 1) % m] ∈
      (walksAux (E M) 3).map (fun w => w.map (· % m)) := by
  have hMpos : 0 < M := by omega
  have h3M : 3 ∣ M := Nat.dvd_trans h3m hmM
  have hM3 : M % 3 = 0 := Nat.mod_eq_zero_of_dvd h3M
  have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hmM hMpos
  have hm3 : 3 ≤ m := Nat.le_of_dvd hmpos h3m
  have hmle : m ≤ M := Nat.le_of_dvd hMpos hmM
  obtain ⟨hp2, _⟩ := isPrimeB_lpf hprime
  have hpltM : p < M := lt_of_lpf_gcd hMpos hmM hg2 hlpf
  obtain ⟨A, B, _, _, hAm, hAorB, hcrt⟩ := setup m M a hMpos hmM
  obtain ⟨r0, hr0M, h0, hr0B⟩ := hcrt 1
  have hr03 : r0 % 3 = 2 := by
    rw [mod_of_dvd_mod h3m h0]; exact ha3
  -- the primes of M dividing r0 divide m
  have hprimes : ∀ q, 2 ≤ q → lpf q = q → q ∣ M → q ∣ r0 → q ∣ m := by
    intro q hq2 hlq hqM hqr
    rcases hAorB q hq2 hlq hqM with h | h
    · exact hAm q hq2 hlq h
    · have h1 := hr0B q h
      rw [Nat.mod_eq_zero_of_dvd hqr, Nat.mod_eq_of_lt (by omega : 1 < q)] at h1
      omega
  -- edge r0 → r1, a step by p
  have e01 := step_p_edge hprime (by omega) hpM hmM hMpos hr0M (by omega) hg2 hlpf h0 hprimes
  obtain ⟨r1, hr1⟩ : ∃ r1, r1 = (r0 + p + M - 1) % M := ⟨_, rfl⟩
  rw [← hr1] at e01
  have hr1M : r1 < M := hr1 ▸ Nat.mod_lt _ hMpos
  have hr1q : ∀ q, q ∣ M → r1 % q = (r0 + (p - 1)) % q := by
    intro q hq
    rw [hr1]
    exact shift_modM r0 p hq (by omega)
  have hm1 : (r0 + (p - 1)) % m = (a + p - 1) % m := by
    rw [add_mod_congr _ h0]
    have e : a + (p - 1) = a + p - 1 := by omega
    rw [e]
  -- r1 is a unit mod M
  have hr1cop : Nat.gcd r1 M = 1 := by
    apply coprime_of_no_prime hMpos
    intro q hq2 hlq hqM hqr
    have hq' : q ∣ r0 + (p - 1) := by
      apply Nat.dvd_of_mod_eq_zero
      rw [← hr1q q hqM]
      exact Nat.mod_eq_zero_of_dvd hqr
    rcases hAorB q hq2 hlq hqM with h | h
    · have hqm := hAm q hq2 hlq h
      have hqa := dvd_of_mod_m hqm hm1 hq'
      have := Nat.le_of_dvd (by decide) (hcop ▸ Nat.dvd_gcd hqa hqm)
      omega
    · have h1 : (r0 + (p - 1)) % q = (1 + (p - 1)) % q := add_mod_congr _ (hr0B q h)
      have e : 1 + (p - 1) = p := by omega
      rw [e, Nat.mod_eq_zero_of_dvd hq'] at h1
      have hqp : q ∣ p := Nat.dvd_of_mod_eq_zero h1.symm
      have hqe := eq_of_dvd_prime hprime hq2 hqp
      exact hpM (Nat.mod_eq_zero_of_dvd (hqe ▸ hqM))
  have hr13 : r1 % 3 ≠ 1 := by
    rw [hr1q 3 h3M]; omega
  -- edge r1 → r2, the unit step u = M - p
  have e12 := step_unit_edge hprime hpM hpltM hr1M hr13 hr1cop
  obtain ⟨r2, hr2⟩ : ∃ r2, r2 = (r1 + (M - p) + M - 1) % M := ⟨_, rfl⟩
  rw [← hr2] at e12
  have hr2M : r2 < M := hr2 ▸ Nat.mod_lt _ hMpos
  have hr2q : ∀ q, q ∣ M → r2 % q = (r0 + (M - 2)) % q := by
    intro q hq
    rw [hr2, shift_modM r1 (M - p) hq (by omega), add_mod_congr _ (hr1q q hq)]
    have e : r0 + (p - 1) + (M - p - 1) = r0 + (M - 2) := by omega
    rw [e]
  have hr23 : r2 % 3 = 0 := by
    rw [hr2q 3 h3M]; omega
  -- edge r2 → r0, the forced step by 3
  have e23 := step_3_edge hMpos hodd h3M hr2M hr23
  have hT : (r2 + 3 + M - 1) % M = r0 := by
    have h1 := shift_modM r2 3 (Nat.dvd_refl M) (by omega)
    rw [Nat.mod_mod] at h1
    rw [h1, add_mod_congr _ (hr2q M (Nat.dvd_refl M))]
    have e : r0 + (M - 2) + (3 - 1) = r0 + M := by omega
    rw [e, add_dvd_mod _ (Nat.dvd_refl M), Nat.mod_eq_of_lt hr0M]
  rw [hT] at e23
  have hw := walk4_of_edges e01 e12 e23 e01
  refine List.mem_map.mpr ⟨_, hw, ?_⟩
  have h1m : r1 % m = (a + p - 1) % m := by
    rw [hr1q m hmM]; exact hm1
  have h2m : r2 % m = (a + m - 2) % m := by
    rw [hr2q m hmM, add_mod_congr _ h0]
    rw [← Nat.add_mod_right (a + (M - 2)) m]
    have e : a + (M - 2) + m = (a + m - 2) + M := by omega
    rw [e, add_dvd_mod _ hmM]
  simp only [List.map_cons, List.map_nil, h0, h1m, h2m]

/-- lcm 15 m is odd for odd m. -/
theorem lcm15_odd {m : Nat} (hm : m % 2 = 1) : Nat.lcm 15 m % 2 = 1 :=
  odd_of_dvd_odd (show 15 * m % 2 = 1 by omega)
    (Nat.lcm_dvd (Nat.dvd_mul_right 15 m) (Nat.dvd_mul_left m 15))

/-- Claim 30, "if", at M0 = lcm(15, m) for odd m (proved-lean). -/
theorem family_a_mem_lcm (p m a : Nat) (hprime : isPrimeB p = true) (hp5 : 5 ≤ p)
    (hp3 : p % 3 = 2) (hm : m % 2 = 1) (hpM : Nat.lcm 15 m % p ≠ 0)
    (ha3 : m % 3 = 0 → a % 3 = 2) (hg2 : 2 ≤ Nat.gcd a m) (hlpf : p < lpf (Nat.gcd a m))
    (hcop : Nat.gcd (a + p + 1) m = 1) :
    [a % m, (a + p - 1) % m, (a + p + 1) % m, a % m, (a + p - 1) % m] ∈
      (walksAux (E (Nat.lcm 15 m)) 3).map (fun w => w.map (· % m)) :=
  family_a_mem p m (Nat.lcm 15 m) a hprime hp5 hp3 (Nat.dvd_lcm_right 15 m)
    (Nat.dvd_trans (by decide) (Nat.dvd_lcm_left 15 m)) (lcm15_odd hm) hpM ha3 hg2 hlpf hcop

/-- Claim 25, "if", at M0 = lcm(15, m) for odd m (proved-lean). -/
theorem family_g_mem_lcm (p m a : Nat) (hprime : isPrimeB p = true) (hp3 : p % 3 = 1)
    (h3m : 3 ∣ m) (hm : m % 2 = 1) (hpM : Nat.lcm 15 m % p ≠ 0) (ha3 : a % 3 = 2)
    (hg2 : 2 ≤ Nat.gcd a m) (hlpf : p < lpf (Nat.gcd a m))
    (hcop : Nat.gcd (a + p - 1) m = 1) :
    [a % m, (a + p - 1) % m, (a + m - 2) % m, a % m, (a + p - 1) % m] ∈
      (walksAux (E (Nat.lcm 15 m)) 3).map (fun w => w.map (· % m)) :=
  family_g_mem p m (Nat.lcm 15 m) a hprime hp3 (Nat.dvd_lcm_right 15 m) h3m (lcm15_odd hm)
    hpM ha3 hg2 hlpf hcop

/-- h_{11,26}(39) at M = 195 (compare `walk195_a`). -/
example : [26 % 39, (26 + 11 - 1) % 39, (26 + 11 + 1) % 39, 26 % 39, (26 + 11 - 1) % 39] ∈
    (walksAux (E 195) 3).map (fun w => w.map (· % 39)) :=
  family_a_mem 11 39 195 26 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- g_{7,11}(33) at M = 165 (compare `walk165`). -/
example : [11 % 33, (11 + 7 - 1) % 33, (11 + 33 - 2) % 33, 11 % 33, (11 + 7 - 1) % 33] ∈
    (walksAux (E 165) 3).map (fun w => w.map (· % 33)) :=
  family_g_mem 7 33 165 11 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- h_{17,38}(57) with a modulus that has a square factor and an extra prime:
M = 3^2 · 5 · 7 · 19 = 5,985 (m = 57). -/
example : [38 % 57, (38 + 17 - 1) % 57, (38 + 17 + 1) % 57, 38 % 57, (38 + 17 - 1) % 57] ∈
    (walksAux (E 5985) 3).map (fun w => w.map (· % 57)) :=
  family_a_mem 17 57 5985 38 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end RowlandMod15
