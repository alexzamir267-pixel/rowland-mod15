import RowlandMod15.FamilyProj

/-!
# T-0052: claim 20 of `admissible/NOTE.md` (which projections keep w_p(m))

Let p >= 5 be prime with p % 3 = 2, m >= p + 2, and M odd with 3 ∣ M and m ∣ M. Then
w_p(m) = (0, p - 1, p + 1, 0, p - 1) lies in P_4^M(m), the reductions mod m of the walks with
four edges in E(M), if and only if 3 ∤ m, p < lpf m and p ∤ M: `family_iff`.

* "If" (`family_conv`): a walk (r0, r1, r2, r0, r1) with r0 = 0 modulo the m-part A of M and
  r0 = -1 modulo the cofactor B. This is the construction of the NOTE with the choice
  r3 = r0 and r0 = -1 modulo every prime of M outside m (so r0 = 2 mod 3, and
  r2 = r0 + p + 1 = p mod those primes, a unit because p ∤ M). The splitting M = A B
  (`split`) and the Chinese remainder step (`crt_zero_neg_one`, from `bezout`) are proved
  here in core Lean.
* "Only if": `conv_three` (3 ∣ m: the second residue is 1 mod 3 and has no successor),
  `conv_lpf` (lpf m < p: the first step from r0 adds q - 1 with q <= lpf m), and
  `family_proj` of T-0049 (p ∣ M; this includes p = lpf m).

Negative control: `checks/WrongFamilyConv.lean` (drops p ∤ M) must fail.
-/

namespace RowlandMod15

/-! ### Bezout and the Chinese remainder step -/

theorem bezout (m n : Nat) :
    ∃ x y : Int, (m : Int) * x + (n : Int) * y = (Nat.gcd m n : Int) := by
  induction m, n using Nat.gcd.induction with
  | H0 n => exact ⟨0, 1, by simp⟩
  | H1 m n _ ih =>
    obtain ⟨x, y, h⟩ := ih
    refine ⟨y - (n / m : Nat) * x, x, ?_⟩
    rw [Nat.gcd_rec m n, ← h]
    have e' : ((n % m : Nat) : Int) + (m : Int) * ((n / m : Nat) : Int) = (n : Int) := by
      exact_mod_cast Nat.mod_add_div n m
    rw [← e']
    grind

/-- For coprime A, B there is r < A B with A ∣ r and B ∣ r + 1. -/
theorem crt_zero_neg_one {A B : Nat} (hA : 0 < A) (hB : 0 < B) (hcop : Nat.gcd A B = 1) :
    ∃ r, r < A * B ∧ A ∣ r ∧ B ∣ r + 1 := by
  obtain ⟨x, y, h⟩ := bezout A B
  rw [hcop] at h
  have hM : (0 : Int) < ((A * B : Nat) : Int) := by
    have : 0 < A * B := Nat.mul_pos hA hB
    exact_mod_cast this
  let z : Int := (-((A : Int) * x)) % ((A * B : Nat) : Int)
  have hz0 : 0 ≤ z := Int.emod_nonneg _ (by omega)
  have hzM : z < ((A * B : Nat) : Int) := Int.emod_lt_of_pos _ hM
  have hzdef : z = -((A : Int) * x) - ((A * B : Nat) : Int) *
      ((-((A : Int) * x)) / ((A * B : Nat) : Int)) := Int.emod_def _ _
  refine ⟨z.toNat, by omega, ?_, ?_⟩
  · have : (A : Int) ∣ ((z.toNat : Nat) : Int) := by
      rw [Int.toNat_of_nonneg hz0, hzdef]
      refine ⟨-x - (B : Int) * ((-((A : Int) * x)) / ((A * B : Nat) : Int)), ?_⟩
      push_cast
      grind
    exact_mod_cast this
  · have : (B : Int) ∣ ((z.toNat + 1 : Nat) : Int) := by
      push_cast
      rw [Int.toNat_of_nonneg hz0, hzdef]
      refine ⟨y - (A : Int) * ((-((A : Int) * x)) / ((A * B : Nat) : Int)), ?_⟩
      push_cast
      grind
    exact_mod_cast this

/-! ### Splitting M into its m-part and a cofactor prime to m -/

/-- Every M > 0 is A B with A ∣ m ^ k, B prime to m and A prime to B. -/
theorem split (m : Nat) : ∀ M, 0 < M →
    ∃ A B k, M = A * B ∧ Nat.gcd A B = 1 ∧ Nat.gcd B m = 1 ∧ A ∣ m ^ k := by
  intro M
  refine Nat.strongRecOn M ?_
  intro M ih hM
  by_cases hg : Nat.gcd M m = 1
  · exact ⟨1, M, 0, by simp, by simp, hg, by simp⟩
  · have hgpos : 0 < Nat.gcd M m := Nat.gcd_pos_of_pos_left _ hM
    have hg2 : 2 ≤ Nat.gcd M m := by omega
    obtain ⟨M', hM'⟩ := Nat.gcd_dvd_left M m
    have hM'pos : 0 < M' := by
      rcases Nat.eq_zero_or_pos M' with h | h
      · rw [h, Nat.mul_zero] at hM'; omega
      · exact h
    have hlt : M' < M := by
      rw [hM']
      have : 1 * M' < Nat.gcd M m * M' := Nat.mul_lt_mul_of_pos_right (by omega) hM'pos
      omega
    obtain ⟨A, B, k, hAB, hcop, hBm, hAk⟩ := ih M' hlt hM'pos
    refine ⟨Nat.gcd M m * A, B, k + 1, ?_, ?_, hBm, ?_⟩
    · exact hM'.trans (by rw [hAB, Nat.mul_assoc])
    · have h1 : Nat.Coprime (Nat.gcd M m) B :=
        Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right M m) (Nat.Coprime.symm hBm)
      exact Nat.Coprime.symm (Nat.Coprime.mul_right (Nat.Coprime.symm h1)
        (Nat.Coprime.symm hcop))
    · rw [Nat.pow_succ, Nat.mul_comm (m ^ k) m]
      exact Nat.mul_dvd_mul (Nat.gcd_dvd_right M m) hAk

/-- A prime q (in the sense of lpf q = q) with q ∤ n is prime to n. -/
theorem coprime_of_prime {q n : Nat} (hq2 : 2 ≤ q) (hlq : lpf q = q) (h : ¬ q ∣ n) :
    Nat.gcd q n = 1 := by
  have hpos : 0 < Nat.gcd q n := Nat.gcd_pos_of_pos_left n (by omega)
  by_cases h1 : Nat.gcd q n = 1
  · exact h1
  · have hle := (lpf_spec q hq2).2.2 (Nat.gcd q n) (by omega) (Nat.gcd_dvd_left q n)
    have hge := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left q n)
    have heq : Nat.gcd q n = q := by omega
    exact absurd (heq ▸ Nat.gcd_dvd_right q n) h

/-- A prime dividing m ^ k divides m. -/
theorem prime_dvd_of_dvd_pow {q m k : Nat} (hq2 : 2 ≤ q) (hlq : lpf q = q) (h : q ∣ m ^ k) :
    q ∣ m := by
  apply Classical.byContradiction
  intro hn
  have hc : Nat.Coprime q (m ^ k) := Nat.Coprime.pow_right k (coprime_of_prime hq2 hlq hn)
  have := Nat.le_of_dvd (by decide) (hc ▸ Nat.dvd_gcd (Nat.dvd_refl q) h)
  omega

/-! ### Edges from successors -/

theorem mem_E_of_succs {M r t : Nat} (hr : r < M) (ht : t ∈ succs M r) : (r, t) ∈ E M := by
  unfold E
  exact List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, List.mem_map.mpr ⟨t, ht, rfl⟩⟩

theorem mod_shift (x a : Nat) {M d : Nat} (hd : d ∣ M) : (x % M + a) % d = (x + a) % d := by
  rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hd, ← Nat.add_mod]

/-! ### The "if" direction -/

/-- Claim 20, "if" (proved-lean): for p prime, p >= 5, p % 3 = 2, m >= p + 2 with 3 ∤ m and
p < lpf m, and M odd with 3 ∣ M, m ∣ M and p ∤ M, the window (0, p - 1, p + 1, 0, p - 1)
is the reduction mod m of a walk with four edges in E(M). -/
theorem family_conv (p m M : Nat) (hprime : isPrimeB p = true) (hp5 : 5 ≤ p)
    (hp3 : p % 3 = 2) (hm : p + 2 ≤ m) (hm3 : m % 3 ≠ 0) (hlpf : p < lpf m)
    (hmM : m ∣ M) (h3M : 3 ∣ M) (hodd : M % 2 = 1) (hpM : M % p ≠ 0) :
    [0, p - 1, p + 1, 0, p - 1] ∈ (walksAux (E M) 3).map (fun w => w.map (· % m)) := by
  obtain ⟨hp2, hlp⟩ := isPrimeB_lpf hprime
  have hMpos : 0 < M := by omega
  have hm2 : 2 ≤ m := by omega
  have hmle : m ≤ M := Nat.le_of_dvd hMpos hmM
  obtain ⟨A, B, k, hAB, hcop, hBm, hAk⟩ := split m M hMpos
  have hApos : 0 < A := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.zero_mul] at hAB; omega)
  have hBpos : 0 < B := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at hAB; omega)
  -- m ∣ A and 3 ∣ B
  have hmA : m ∣ A := Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm hBm) (hAB ▸ hmM)
  have h3m : Nat.gcd 3 m = 1 :=
    coprime_of_prime (by decide) (by decide) (fun h => hm3 (Nat.mod_eq_zero_of_dvd h))
  have h3A : Nat.Coprime 3 A :=
    Nat.Coprime.coprime_dvd_right hAk (Nat.Coprime.pow_right k h3m)
  have h3B : 3 ∣ B := Nat.Coprime.dvd_of_dvd_mul_left h3A (hAB ▸ h3M)
  -- primes of A are primes of m, hence > p
  have primeA : ∀ q, 2 ≤ q → lpf q = q → q ∣ A → p < q := by
    intro q hq2 hlq hqA
    have hqm := prime_dvd_of_dvd_pow hq2 hlq (Nat.dvd_trans hqA hAk)
    have := (lpf_spec m hm2).2.2 q hq2 hqm
    omega
  -- a prime of M divides A or B
  have primeAB : ∀ q, 2 ≤ q → lpf q = q → q ∣ M → q ∣ A ∨ q ∣ B := by
    intro q hq2 hlq hqM
    by_cases hqB : q ∣ B
    · exact Or.inr hqB
    · exact Or.inl (Nat.Coprime.dvd_of_dvd_mul_right (coprime_of_prime hq2 hlq hqB)
        (hAB ▸ hqM))
  -- the Chinese remainder step
  obtain ⟨r0, hr0M, hAr0, hBr0⟩ := crt_zero_neg_one hApos hBpos hcop
  rw [← hAB] at hr0M
  have hmr0 : m ∣ r0 := Nat.dvd_trans hmA hAr0
  have hr03 : r0 % 3 = 2 := by
    have := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h3B hBr0)
    omega
  have hM3 : M % 3 = 0 := Nat.mod_eq_zero_of_dvd h3M
  -- the residues
  let r1 := (r0 + p + M - 1) % M
  let r2 := (r1 + 3 + M - 1) % M
  have hr1M : r1 < M := Nat.mod_lt _ hMpos
  have hr2M : r2 < M := Nat.mod_lt _ hMpos
  have hr1q : ∀ q, q ∣ M → r1 % q = (r0 + (p - 1)) % q := by
    intro q hq
    show (r0 + p + M - 1) % M % q = _
    rw [Nat.mod_mod_of_dvd _ hq]
    have e : r0 + p + M - 1 = (r0 + (p - 1)) + M := by omega
    rw [e, add_dvd_mod _ hq]
  have hr2q : ∀ q, q ∣ M → r2 % q = (r0 + (p + 1)) % q := by
    intro q hq
    show (r1 + 3 + M - 1) % M % q = _
    rw [Nat.mod_mod_of_dvd _ hq]
    have e : r1 + 3 + M - 1 = (r1 + 2) + M := by omega
    rw [e, add_dvd_mod _ hq, Nat.add_mod, hr1q q hq, ← Nat.add_mod]
    have e2 : r0 + (p - 1) + 2 = r0 + (p + 1) := by omega
    rw [e2]
  have hr13 : r1 % 3 = 0 := by
    rw [hr1q 3 h3M]; omega
  have hr23 : r2 % 3 = 2 := by
    rw [hr2q 3 h3M]; omega
  -- edge r0 → r1: a step by p
  have e01 : (r0, r1) ∈ E M := by
    apply mem_E_of_succs hr0M
    have hG : m ≤ Nat.gcd r0 M :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hMpos) (Nat.dvd_gcd hmr0 hmM)
    have hG2 : 2 ≤ Nat.gcd r0 M := by omega
    obtain ⟨hQd, hQ2, _⟩ := lpf_spec _ hG2
    have hQlpf : lpf (lpf (Nat.gcd r0 M)) = lpf (Nat.gcd r0 M) := lpf_lpf hG2
    have hQM : lpf (Nat.gcd r0 M) ∣ M := Nat.dvd_trans hQd (Nat.gcd_dvd_right _ _)
    have hQr : lpf (Nat.gcd r0 M) ∣ r0 := Nat.dvd_trans hQd (Nat.gcd_dvd_left _ _)
    have hpQ : p < lpf (Nat.gcd r0 M) := by
      rcases primeAB _ hQ2 hQlpf hQM with h | h
      · exact primeA _ hQ2 hQlpf h
      · have h1 : lpf (Nat.gcd r0 M) ∣ 1 := (Nat.dvd_add_right hQr).mp (Nat.dvd_trans h hBr0)
        have := Nat.le_of_dvd (by decide) h1
        omega
    unfold succs
    have hA : ¬ (M % 3 = 0 ∧ r0 % 3 = 1) := by omega
    rw [if_neg hA, if_neg (by omega)]
    refine List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩, rfl⟩
    simp [hprime, hpM, show 3 ≤ p by omega]
  -- edge r1 → r2: the forced step by 3
  have e12 : (r1, r2) ∈ E M := by
    apply mem_E_of_succs hr1M
    have hG3 : 3 ∣ Nat.gcd r1 M := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hr13) h3M
    have hGpos : 0 < Nat.gcd r1 M := Nat.gcd_pos_of_pos_right _ hMpos
    have hG3le : 3 ≤ Nat.gcd r1 M := Nat.le_of_dvd hGpos hG3
    have hGodd : Nat.gcd r1 M % 2 = 1 := odd_of_dvd_odd hodd (Nat.gcd_dvd_right _ _)
    have hQ : lpf (Nat.gcd r1 M) = 3 :=
      lpf_eq_three (by omega) hGodd (Nat.mod_eq_zero_of_dvd hG3)
    unfold succs
    have hA : ¬ (M % 3 = 0 ∧ r1 % 3 = 1) := by omega
    rw [if_neg hA, if_neg (by omega)]
    refine List.mem_map.mpr ⟨3, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩, rfl⟩
    simp [hQ]
  -- r2 is prime to M
  have hr2cop : Nat.gcd r2 M = 1 := by
    apply Classical.byContradiction
    intro hne
    have hGpos : 0 < Nat.gcd r2 M := Nat.gcd_pos_of_pos_right _ hMpos
    have hG2 : 2 ≤ Nat.gcd r2 M := by omega
    obtain ⟨hQd, hQ2, _⟩ := lpf_spec _ hG2
    have hQlpf := lpf_lpf hG2
    have hQM : lpf (Nat.gcd r2 M) ∣ M := Nat.dvd_trans hQd (Nat.gcd_dvd_right _ _)
    have hQr : lpf (Nat.gcd r2 M) ∣ r2 := Nat.dvd_trans hQd (Nat.gcd_dvd_left _ _)
    have hQr' : lpf (Nat.gcd r2 M) ∣ r0 + (p + 1) := by
      have := hr2q _ hQM
      exact Nat.dvd_of_mod_eq_zero (this ▸ Nat.mod_eq_zero_of_dvd hQr)
    have hQodd : lpf (Nat.gcd r2 M) % 2 = 1 := odd_of_dvd_odd hodd hQM
    rcases primeAB _ hQ2 hQlpf hQM with h | h
    · have hp1 : lpf (Nat.gcd r2 M) ∣ p + 1 :=
        (Nat.dvd_add_right (Nat.dvd_trans h hAr0)).mp hQr'
      have := Nat.le_of_dvd (by omega) hp1
      have := primeA _ hQ2 hQlpf h
      have hpodd : p % 2 = 1 := by
        have := (lpf_spec p hp2).2.2 2 (by decide)
        have h2 : ¬ 2 ∣ p := fun h2 => by have := this h2; omega
        omega
      omega
    · have e : r0 + (p + 1) = (r0 + 1) + p := by omega
      rw [e] at hQr'
      have hpd : lpf (Nat.gcd r2 M) ∣ p := (Nat.dvd_add_right (Nat.dvd_trans h hBr0)).mp hQr'
      have hle := (lpf_spec p hp2).2.2 _ hQ2 hpd
      have hge := Nat.le_of_dvd (by omega) hpd
      have heq : lpf (Nat.gcd r2 M) = p := by omega
      exact hpM (Nat.mod_eq_zero_of_dvd (heq ▸ hQM))
  -- edge r2 → r0: u = M - p is a unit
  have e20 : (r2, r0) ∈ E M := by
    apply mem_E_of_succs hr2M
    unfold succs
    have hA : ¬ (M % 3 = 0 ∧ r2 % 3 = 1) := by omega
    rw [if_neg hA, if_pos hr2cop]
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
    refine List.mem_map.mpr ⟨M - p, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
      by simp [hu]⟩, ?_⟩
    show (r2 + (M - p) + M - 1) % M = r0
    have e1 : r2 + (M - p) + M - 1 = r2 + (2 * M - p - 1) := by omega
    rw [e1, mod_shift _ _ (Nat.dvd_refl M)]
    have e2 : r1 + 3 + M - 1 + (2 * M - p - 1) = r1 + (3 * M - p + 1) := by omega
    rw [e2, mod_shift _ _ (Nat.dvd_refl M)]
    have e3 : r0 + p + M - 1 + (3 * M - p + 1) = r0 + M * 4 := by omega
    rw [e3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr0M]
  have hw := walk4_of_edges e01 e12 e20 e01
  refine List.mem_map.mpr ⟨_, hw, ?_⟩
  have h0 : r0 % m = 0 := Nat.mod_eq_zero_of_dvd hmr0
  have h1 : r1 % m = p - 1 := by
    rw [hr1q m hmM, mod_add_of_zero h0, Nat.mod_eq_of_lt (by omega)]
  have h2 : r2 % m = p + 1 := by
    rw [hr2q m hmM, mod_add_of_zero h0, Nat.mod_eq_of_lt (by omega)]
  simp only [List.map_cons, List.map_nil, h0, h1, h2]

/-! ### The "only if" direction -/

/-- If 3 ∣ m (and m ∣ M), the second residue p - 1 is 1 mod 3 and has no successor. -/
theorem conv_three (p m M : Nat) (hp2 : 2 ≤ p) (hp3 : p % 3 = 2) (h3m : 3 ∣ m) (hmM : m ∣ M) :
    [0, p - 1, p + 1, 0, p - 1] ∉ (walksAux (E M) 3).map (fun w => w.map (· % m)) := by
  intro hw
  obtain ⟨w, hw, hred⟩ := List.mem_map.mp hw
  obtain ⟨r0, r1, r2, r3, r4, rfl, _, e12, _, _⟩ := walk4_inv hw
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at hred
  obtain ⟨_, h1, _⟩ := hred
  obtain ⟨_, ht⟩ := mem_E_inv e12
  have hr13 : r1 % 3 = 1 := by
    rw [← Nat.mod_mod_of_dvd r1 h3m, h1]; omega
  have hM3 : M % 3 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h3m hmM)
  unfold succs at ht
  rw [if_pos ⟨hM3, hr13⟩] at ht
  simp at ht

/-- If lpf m < p (and m ∣ M), the first step from r0 = 0 (mod m) adds q - 1 with
q <= lpf m < p, so it cannot reach p - 1 (mod m). -/
theorem conv_lpf (p m M : Nat) (hp2 : 2 ≤ p) (hm : p + 2 ≤ m) (hlpf : lpf m < p)
    (hmM : m ∣ M) :
    [0, p - 1, p + 1, 0, p - 1] ∉ (walksAux (E M) 3).map (fun w => w.map (· % m)) := by
  intro hw
  obtain ⟨w, hw, hred⟩ := List.mem_map.mp hw
  obtain ⟨r0, r1, r2, r3, r4, rfl, e01, _, _, _⟩ := walk4_inv hw
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at hred
  obtain ⟨h0, h1, _⟩ := hred
  obtain ⟨hrM, ht⟩ := mem_E_inv e01
  have hMpos : 0 < M := by omega
  have hmG : m ∣ Nat.gcd r0 M := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) hmM
  have hGpos : 0 < Nat.gcd r0 M := Nat.gcd_pos_of_pos_right _ hMpos
  have hmle : m ≤ Nat.gcd r0 M := Nat.le_of_dvd hGpos hmG
  obtain ⟨_, q, hq, hqc, rfl⟩ := succ_shared ht (by omega)
  have hG2 : 2 ≤ Nat.gcd r0 M := by omega
  obtain ⟨_, hQ2, _⟩ := lpf_spec _ hG2
  -- lpf (gcd r0 M) <= lpf m
  have hm2 : 2 ≤ m := by omega
  obtain ⟨hlm, hlm2, _⟩ := lpf_spec m hm2
  have hQle := (lpf_spec _ hG2).2.2 _ hlm2 (Nat.dvd_trans hlm hmG)
  have hq2 : 2 ≤ q := by rcases hqc with h | h <;> omega
  have htm : (r0 + q + M - 1) % M % m = (q - 1) % m := by
    rw [Nat.mod_mod_of_dvd _ hmM]
    have e : r0 + q + M - 1 = r0 + ((q - 1) + M) := by omega
    rw [e, mod_add_of_zero h0, add_dvd_mod _ hmM]
  rw [htm, Nat.mod_eq_of_lt (by omega)] at h1
  omega

/-- Claim 20 of `admissible/NOTE.md` (proved-lean): for p prime, p >= 5, p % 3 = 2,
m >= p + 2, and M odd with 3 ∣ M and m ∣ M, the window w_p(m) is in P_4^M(m) if and only if
3 ∤ m, p < lpf m and p ∤ M. -/
theorem family_iff (p m M : Nat) (hprime : isPrimeB p = true) (hp5 : 5 ≤ p)
    (hp3 : p % 3 = 2) (hm : p + 2 ≤ m) (hmM : m ∣ M) (h3M : 3 ∣ M) (hodd : M % 2 = 1) :
    [0, p - 1, p + 1, 0, p - 1] ∈ (walksAux (E M) 3).map (fun w => w.map (· % m)) ↔
      (m % 3 ≠ 0 ∧ p < lpf m ∧ M % p ≠ 0) := by
  constructor
  · intro hw
    have hm3 : m % 3 ≠ 0 := fun h =>
      conv_three p m M (by omega) hp3 (Nat.dvd_of_mod_eq_zero h) hmM hw
    have hpM : M % p ≠ 0 := by
      intro h
      have h3p : Nat.gcd 3 p = 1 :=
        coprime_of_prime (by decide) (by decide) (fun h => by
          have := Nat.mod_eq_zero_of_dvd h; omega)
      exact family_proj p m M hp5 hp3 hm hmM
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd h3p h3M (Nat.dvd_of_mod_eq_zero h)) hodd hw
    refine ⟨hm3, ?_, hpM⟩
    apply Classical.byContradiction
    intro hn
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hn) with h | h
    · exact conv_lpf p m M (by omega) hm h hmM hw
    · -- p = lpf m divides m, hence M
      have hpm : p ∣ m := h ▸ (lpf_spec m (by omega)).1
      exact hpM (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hpm hmM))
  · rintro ⟨hm3, hlpf, hpM⟩
    exact family_conv p m M hprime hp5 hp3 hm hm3 hlpf hmM h3M hodd hpM

/-- M = 195 = 3 · 5 · 13, p = 11, m = 13: the walk exists (compare `walk195`). -/
example : [0, 10, 12, 0, 10] ∈ (walksAux (E 195) 3).map (fun w => w.map (· % 13)) :=
  family_conv 11 13 195 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- A modulus with square factors: M = 3^2 · 5 · 13^2 = 7,605, p = 11, m = 13. -/
example : [0, 10, 12, 0, 10] ∈ (walksAux (E 7605) 3).map (fun w => w.map (· % 13)) :=
  family_conv 11 13 7605 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

end RowlandMod15
