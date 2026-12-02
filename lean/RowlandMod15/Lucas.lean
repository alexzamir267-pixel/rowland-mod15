import RowlandMod15.Basic
/-
T-0014, part 1: the arithmetic needed to replay `certificate.json` in the kernel.

* `Prime' p`: p >= 2 and every divisor d >= 2 of p equals p.
* `pigeonhole`: an injective map from [0, k) into [0, m) has k <= m.
* `prime_dvd_mul`: Euclid's lemma, from `Nat.Coprime` in Lean core.
* `lucas`: Lucas's primality test. If a^(n-1) = 1 (mod n), n - 1 is the product of the
  listed prime powers, and a^((n-1)/q) /= 1 (mod n) for every listed q, then n is prime.
* `lpf_of_fac`: if c is the product of prime powers, lpf c is the least listed prime.
* `powMod`: modular exponentiation by repeated squaring, proved equal to a^e % n.

Core Lean only; no Mathlib.
-/
namespace RowlandMod15

def Prime' (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, 2 ≤ d → d ∣ p → d = p

theorem prime_two : Prime' 2 := by
  refine ⟨Nat.le_refl 2, fun d hd hdv => ?_⟩
  have := Nat.le_of_dvd (by decide) hdv
  omega

theorem lpf_prime {n : Nat} (hn : 2 ≤ n) : Prime' (lpf n) := by
  obtain ⟨hdvd, h2, hmin⟩ := lpf_spec n hn
  refine ⟨h2, fun d hd hdv => ?_⟩
  have h1 := hmin d hd (Nat.dvd_trans hdv hdvd)
  have h2' := Nat.le_of_dvd (by omega) hdv
  omega

/-! ### Pigeonhole -/

theorem pigeonhole : ∀ (m k : Nat) (f : Nat → Nat), (∀ i, i < k → f i < m) →
    (∀ i j, i < k → j < k → f i = f j → i = j) → k ≤ m := by
  intro m
  induction m with
  | zero =>
    intro k f hf _
    rcases Nat.eq_zero_or_pos k with h | h
    · omega
    · have := hf 0 h; omega
  | succ m ih =>
    intro k f hf hinj
    by_cases hex : ∃ i, i < k ∧ f i = m
    · obtain ⟨i0, hi0, hfi0⟩ := hex
      let g : Nat → Nat := fun j => f (if j < i0 then j else j + 1)
      have hg : ∀ j, j < k - 1 → g j < m := by
        intro j hj
        have hidx : (if j < i0 then j else j + 1) < k := by split <;> omega
        have hne : (if j < i0 then j else j + 1) ≠ i0 := by split <;> omega
        have hlt := hf _ hidx
        have hneq : f (if j < i0 then j else j + 1) ≠ m := by
          intro h
          exact hne (hinj _ _ hidx hi0 (h.trans hfi0.symm))
        show f (if j < i0 then j else j + 1) < m
        omega
      have hginj : ∀ i j, i < k - 1 → j < k - 1 → g i = g j → i = j := by
        intro i j hi hj hij
        have hidx1 : (if i < i0 then i else i + 1) < k := by split <;> omega
        have hidx2 : (if j < i0 then j else j + 1) < k := by split <;> omega
        have := hinj _ _ hidx1 hidx2 hij
        split at this <;> split at this <;> omega
      have := ih (k - 1) g hg hginj
      omega
    · have hf' : ∀ i, i < k → f i < m := by
        intro i hi
        have h1 := hf i hi
        have h2 : f i ≠ m := fun h => hex ⟨i, hi, h⟩
        omega
      have := ih k f hf' hinj
      omega

/-! ### Euclid's lemma -/

theorem prime_dvd_mul {r x y : Nat} (hr : Prime' r) (h : r ∣ x * y) : r ∣ x ∨ r ∣ y := by
  by_cases hx : r ∣ x
  · exact Or.inl hx
  · right
    have hg1 : Nat.gcd r x ∣ r := Nat.gcd_dvd_left r x
    have hpos : 0 < Nat.gcd r x := Nat.gcd_pos_of_pos_left x (by have := hr.1; omega)
    have hcop : Nat.Coprime r x := by
      show Nat.gcd r x = 1
      by_cases h2 : 2 ≤ Nat.gcd r x
      · have := hr.2 _ h2 hg1
        exact absurd (this ▸ Nat.gcd_dvd_right r x) hx
      · omega
    exact Nat.Coprime.dvd_of_dvd_mul_left hcop h

theorem prime_dvd_pow {r q : Nat} (hr : Prime' r) : ∀ e, r ∣ q ^ e → r ∣ q := by
  intro e
  induction e with
  | zero =>
    intro h
    rw [Nat.pow_zero] at h
    have := Nat.le_of_dvd (by decide) h
    have := hr.1
    omega
  | succ e ih =>
    intro h
    rw [Nat.pow_succ] at h
    rcases prime_dvd_mul hr h with h1 | h1
    · exact ih h1
    · exact h1

/-- A factor entry is (q, e, i): the prime q, its exponent e, and the index i of the
certificate that proves q prime (ignored when q = 2). -/
abbrev Fac := Nat × Nat × Nat

def prodPow : List Fac → Nat
  | [] => 1
  | f :: fs => f.1 ^ f.2.1 * prodPow fs

theorem prime_dvd_prodPow {r : Nat} (hr : Prime' r) :
    ∀ fs : List Fac, r ∣ prodPow fs → ∃ f ∈ fs, r ∣ f.1 := by
  intro fs
  induction fs with
  | nil =>
    intro h
    have := Nat.le_of_dvd (by decide) h
    have := hr.1
    simp [prodPow] at *; omega
  | cons f fs ih =>
    intro h
    rcases prime_dvd_mul hr h with h1 | h1
    · exact ⟨f, List.mem_cons_self, prime_dvd_pow hr _ h1⟩
    · obtain ⟨g, hg, hrg⟩ := ih h1
      exact ⟨g, List.mem_cons_of_mem _ hg, hrg⟩

theorem dvd_prodPow : ∀ (fs : List Fac) (f : Fac), f ∈ fs → 1 ≤ f.2.1 → f.1 ∣ prodPow fs := by
  intro fs
  induction fs with
  | nil => intro f hf; simp at hf
  | cons g fs ih =>
    intro f hf he
    rcases List.mem_cons.mp hf with h | h
    · subst h
      show f.1 ∣ f.1 ^ f.2.1 * prodPow fs
      apply Nat.dvd_mul_right_of_dvd
      obtain ⟨e, he'⟩ : ∃ e, f.2.1 = e + 1 := ⟨f.2.1 - 1, by omega⟩
      rw [he', Nat.pow_succ]
      exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_mul_left_of_dvd (ih f h he) _

/-! ### Modular arithmetic helpers -/

theorem mod_one_mul {x y n : Nat} (hx : x % n = 1) : (x * y) % n = y % n := by
  rw [Nat.mul_mod, hx, Nat.one_mul, Nat.mod_mod]

theorem pow_mul_mod_one {a t n : Nat} (hn : 2 ≤ n) (h : a ^ t % n = 1) (m : Nat) :
    a ^ (t * m) % n = 1 := by
  rw [Nat.pow_mul, Nat.pow_mod, h, Nat.one_pow]
  exact Nat.mod_eq_of_lt (by omega)

section lucas
variable {n a : Nat} {fs : List Fac}

theorem reduce_order (hn : 2 ≤ n) (hpow : a ^ (n - 1) % n = 1) :
    ∀ t, 1 ≤ t → a ^ t % n = 1 → ∃ t', 1 ≤ t' ∧ t' ≤ t ∧ t' ∣ n - 1 ∧ a ^ t' % n = 1 := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht hat
    have hsplit := Nat.div_add_mod (n - 1) t
    have hr : a ^ ((n - 1) % t) % n = 1 := by
      have h1 : a ^ (n - 1) = a ^ (t * ((n - 1) / t)) * a ^ ((n - 1) % t) := by
        rw [← Nat.pow_add, hsplit]
      rw [h1, mod_one_mul (pow_mul_mod_one hn hat _)] at hpow
      exact hpow
    by_cases h0 : (n - 1) % t = 0
    · exact ⟨t, ht, Nat.le_refl t, Nat.dvd_of_mod_eq_zero h0, hat⟩
    · have hlt : (n - 1) % t < t := Nat.mod_lt _ (by omega)
      obtain ⟨t', h1, h2, h3, h4⟩ := ih _ hlt (by omega) hr
      exact ⟨t', h1, by omega, h3, h4⟩

theorem lucas (hn : 2 ≤ n) (hprod : prodPow fs = n - 1) (hfs : ∀ f ∈ fs, Prime' f.1)
    (hpow : a ^ (n - 1) % n = 1) (hq : ∀ f ∈ fs, a ^ ((n - 1) / f.1) % n ≠ 1) :
    Prime' n := by
  -- (A) the order of a modulo n is n - 1
  have hA : ∀ t, 1 ≤ t → t < n - 1 → a ^ t % n ≠ 1 := by
    intro t ht1 ht2 hat
    obtain ⟨t', h1, h2, h3, h4⟩ := reduce_order hn hpow t ht1 hat
    obtain ⟨k, hk⟩ := h3
    have hk2 : 2 ≤ k := by
      rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with h | h | h
      · rw [h, Nat.mul_zero] at hk; omega
      · rw [h, Nat.mul_one] at hk; omega
      · exact h
    have hr := lpf_prime hk2
    have hrk := (lpf_spec k hk2).1
    have hrn : lpf k ∣ prodPow fs := by
      rw [hprod, hk]; exact Nat.dvd_mul_left_of_dvd hrk _
    obtain ⟨f, hf, hrf⟩ := prime_dvd_prodPow hr fs hrn
    have hreq : lpf k = f.1 := (hfs f hf).2 _ hr.1 hrf
    obtain ⟨j, hj⟩ := hrk
    have hdiv : (n - 1) / f.1 = t' * j := by
      rw [hk, hj, ← hreq, Nat.mul_left_comm]
      exact Nat.mul_div_cancel_left _ (by have := hr.1; omega)
    exact hq f hf (by rw [hdiv]; exact pow_mul_mod_one hn h4 j)
  -- (B) a^i for 1 <= i <= n - 1 are distinct mod n
  have hB : ∀ i j, 1 ≤ i → i < j → j ≤ n - 1 → a ^ i % n ≠ a ^ j % n := by
    intro i j hi hij hj heq
    have h1 : a ^ (n - 1 - j + i) % n = 1 := by
      have : a ^ (n - 1 - j + i) % n = a ^ (n - 1 - j + j) % n := by
        rw [Nat.pow_add, Nat.pow_add, Nat.mul_mod, heq, ← Nat.mul_mod]
      rw [this, show n - 1 - j + j = n - 1 by omega]
      exact hpow
    exact hA _ (by omega) (by omega) h1
  -- (C) no power is 0 mod n
  have hC : ∀ i, i ≤ n - 1 → a ^ i % n ≠ 0 := by
    intro i hi h0
    have : a ^ (n - 1) = a ^ i * a ^ (n - 1 - i) := by
      rw [← Nat.pow_add, show i + (n - 1 - i) = n - 1 by omega]
    rw [this, Nat.mul_mod, h0, Nat.zero_mul, Nat.zero_mod] at hpow
    exact absurd hpow (by decide)
  -- (D) every residue 1 <= d < n is a power of a
  have hD : ∀ d, 1 ≤ d → d < n → ∃ i, 1 ≤ i ∧ i ≤ n - 1 ∧ a ^ i % n = d := by
    intro d hd1 hd2
    apply Classical.byContradiction
    intro hno
    let f : Nat → Nat := fun i => if i < n - 1 then a ^ (i + 1) % n - 1 else d - 1
    have hf : ∀ i, i < n → f i < n - 1 := by
      intro i _
      show (if i < n - 1 then a ^ (i + 1) % n - 1 else d - 1) < n - 1
      split
      · have := Nat.mod_lt (a ^ (i + 1)) (by omega : n > 0)
        have := hC (i + 1) (by omega)
        omega
      · omega
    have hinj : ∀ i j, i < n → j < n → f i = f j → i = j := by
      intro i j hi hj hij
      simp only [f] at hij
      have hne : ∀ i, i < n - 1 → a ^ (i + 1) % n ≠ d := fun i hi h =>
        hno ⟨i + 1, by omega, by omega, h⟩
      split at hij <;> split at hij
      · rename_i h1 h2
        have c1 := hC (i + 1) (by omega)
        have c2 := hC (j + 1) (by omega)
        have heq : a ^ (i + 1) % n = a ^ (j + 1) % n := by omega
        rcases Nat.lt_trichotomy i j with h | h | h
        · exact absurd heq (hB _ _ (by omega) (by omega) (by omega))
        · exact h
        · exact absurd heq.symm (hB _ _ (by omega) (by omega) (by omega))
      · rename_i h1 h2
        have := hC (i + 1) (by omega)
        exact absurd (by omega : a ^ (i + 1) % n = d) (hne i h1)
      · rename_i h1 h2
        have := hC (j + 1) (by omega)
        exact absurd (by omega : a ^ (j + 1) % n = d) (hne j h2)
      · omega
    have := pigeonhole (n - 1) n f hf hinj
    omega
  -- (E) no proper divisor
  refine ⟨hn, fun d hd hdv => ?_⟩
  have hle := Nat.le_of_dvd (by omega) hdv
  apply Classical.byContradiction
  intro hne
  obtain ⟨i, hi1, hi2, hid⟩ := hD d (by omega) (by omega)
  have h1 : (a ^ (n - 1 - i) * d) % n = 1 := by
    have : a ^ (n - 1) = a ^ (n - 1 - i) * a ^ i := by
      rw [← Nat.pow_add, show n - 1 - i + i = n - 1 by omega]
    rw [this, Nat.mul_mod, hid] at hpow
    rw [Nat.mul_mod, Nat.mod_eq_of_lt (show d < n by omega)]
    exact hpow
  have h2 : (a ^ (n - 1 - i) * d) % n % d = 0 := by
    rw [Nat.mod_mod_of_dvd _ hdv]; exact Nat.mul_mod_left _ _
  rw [h1, Nat.mod_eq_of_lt (by omega)] at h2
  exact absurd h2 (by decide)

end lucas

/-! ### Least prime factor from a factorization -/

def minQ : List Fac → Nat
  | [] => 0
  | [f] => f.1
  | f :: g :: fs => min f.1 (minQ (g :: fs))

theorem minQ_le : ∀ (fs : List Fac) (f : Fac), f ∈ fs → minQ fs ≤ f.1 := by
  intro fs
  induction fs with
  | nil => intro f hf; simp at hf
  | cons g fs ih =>
    intro f hf
    cases fs with
    | nil => simp at hf; subst hf; simp [minQ]
    | cons h fs =>
      rcases List.mem_cons.mp hf with h1 | h1
      · subst h1; simp only [minQ]; exact Nat.min_le_left _ _
      · have := ih f h1; simp only [minQ]; exact Nat.le_trans (Nat.min_le_right _ _) this

theorem minQ_mem : ∀ (fs : List Fac), fs ≠ [] → ∃ f ∈ fs, f.1 = minQ fs := by
  intro fs
  induction fs with
  | nil => intro h; exact absurd rfl h
  | cons g fs ih =>
    intro _
    cases fs with
    | nil => exact ⟨g, List.mem_cons_self, rfl⟩
    | cons h fs =>
      obtain ⟨f, hf, hfe⟩ := ih (by simp)
      simp only [minQ]
      by_cases hle : g.1 ≤ minQ (h :: fs)
      · exact ⟨g, List.mem_cons_self, (Nat.min_eq_left hle).symm⟩
      · exact ⟨f, List.mem_cons_of_mem _ hf, by rw [hfe, Nat.min_eq_right (by omega)]⟩

theorem lpf_of_fac {c : Nat} {fs : List Fac} (hc : 2 ≤ c) (hprod : prodPow fs = c)
    (hne : fs ≠ []) (hfs : ∀ f ∈ fs, Prime' f.1 ∧ 1 ≤ f.2.1) : lpf c = minQ fs := by
  obtain ⟨hdvd, h2, hmin⟩ := lpf_spec c hc
  obtain ⟨f, hf, hfe⟩ := minQ_mem fs hne
  have hup : lpf c ≤ minQ fs := by
    rw [← hfe]
    exact hmin _ (hfs f hf).1.1 (hprod ▸ dvd_prodPow fs f hf (hfs f hf).2)
  obtain ⟨g, hg, hrg⟩ := prime_dvd_prodPow (lpf_prime hc) fs (hprod ▸ hdvd)
  have heq : lpf c = g.1 := (hfs g hg).1.2 _ h2 hrg
  have := minQ_le fs g hg
  omega

/-! ### Modular exponentiation by squaring -/

/-- `powModAux fuel b e n = b ^ e % n`; each level halves e, so fuel >= log2 e + 1 means
the direct branch `b ^ e % n` (fuel 0) is only reached with e = 0. -/
def powModAux : Nat → Nat → Nat → Nat → Nat
  | 0, b, e, n => b ^ e % n
  | fuel + 1, b, e, n =>
    if e = 0 then 1 % n
    else if e % 2 = 0 then (powModAux fuel b (e / 2) n) ^ 2 % n
    else (powModAux fuel b (e / 2) n) ^ 2 % n * b % n

theorem powModAux_eq : ∀ fuel b e n, powModAux fuel b e n = b ^ e % n := by
  intro fuel
  induction fuel with
  | zero => intro b e n; rfl
  | succ fuel ih =>
    intro b e n
    simp only [powModAux, ih]
    have hsplit := Nat.div_add_mod e 2
    split
    · rename_i h; subst h; rfl
    · split
      · rename_i _ h
        conv => rhs; rw [← hsplit, h, Nat.add_zero, Nat.pow_mul]
        rw [← Nat.pow_mod, Nat.pow_right_comm]
      · rename_i _ h
        have h1 : e % 2 = 1 := by omega
        conv => rhs; rw [← hsplit, h1, Nat.pow_add, Nat.pow_mul, Nat.pow_one]
        rw [← Nat.pow_mod, Nat.pow_right_comm]
        conv => lhs; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

def powMod (b e n : Nat) : Nat := powModAux 160 b e n

theorem powMod_eq (b e n : Nat) : powMod b e n = b ^ e % n := powModAux_eq _ _ _ _

end RowlandMod15
