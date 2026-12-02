import RowlandMod15.Basic
/-
T-0010: the inclusion half of Theorem 2 (onestep/NOTE.md) for every modulus, and
its corollary for windows of any length.

`E m` is the candidate edge set of families/window_coverage.py (`candidate_edges`),
written as a list. `edge_mem_E` proves that every step from an admissible integer is
an edge of `E m`, for every m >= 1 (the paper needs only odd m >= 3).
`window_mem` lifts this to windows of k + 1 consecutive states: every such window,
reduced mod m, is a walk in `walksAux (E m) k`, the walks with k + 1 edges.
-/
namespace RowlandMod15

/-- Primality test used in the definition of E(m): p >= 2 and its least divisor is p. -/
def isPrimeB (p : Nat) : Bool := decide (2 ≤ p) && lpf p == p

/-- Edge test, following `candidate_edges` in families/window_coverage.py.
Successors of r are written (r + p + m - 1) % m, i.e. r + p - 1 mod m. -/
def edgeB (m r t : Nat) : Bool :=
  if m % 3 = 0 ∧ r % 3 = 1 then false
  else if Nat.gcd r m = 1 then
    (List.range m).any fun u => Nat.gcd u m == 1 && t == (r + u + m - 1) % m
  else
    (List.range (lpf (Nat.gcd r m) + 1)).any fun p =>
      (p == lpf (Nat.gcd r m) || (decide (3 ≤ p) && isPrimeB p && m % p != 0)) &&
        t == (r + p + m - 1) % m

/-- Successors of r in E(m), generated directly (distinct u, or distinct p < m, give distinct
targets), so that building E(m) costs O(m^2) operations rather than O(m^3). -/
def succs (m r : Nat) : List Nat :=
  if m % 3 = 0 ∧ r % 3 = 1 then []
  else if Nat.gcd r m = 1 then
    ((List.range m).filter fun u => Nat.gcd u m == 1).map fun u => (r + u + m - 1) % m
  else
    ((List.range (lpf (Nat.gcd r m) + 1)).filter fun p =>
      p == lpf (Nat.gcd r m) || (decide (3 ≤ p) && isPrimeB p && m % p != 0)).map
        fun p => (r + p + m - 1) % m

/-- The candidate edge set E(m) as a list of pairs (r, t) with r < m. -/
def E (m : Nat) : List (Nat × Nat) :=
  (List.range m).flatMap fun r => (succs m r).map fun t => (r, t)

/-- Every pair accepted by the edge test `edgeB` is in the list E(m). -/
theorem mem_E {m r t : Nat} (hr : r < m) (h : edgeB m r t = true) : (r, t) ∈ E m := by
  unfold E
  rw [List.mem_flatMap]
  refine ⟨r, List.mem_range.mpr hr, ?_⟩
  rw [List.mem_map]
  refine ⟨t, ?_, rfl⟩
  unfold edgeB at h
  unfold succs
  by_cases h1 : m % 3 = 0 ∧ r % 3 = 1
  · rw [if_pos h1] at h; exact absurd h (by decide)
  · rw [if_neg h1] at h ⊢
    by_cases h2 : Nat.gcd r m = 1
    · rw [if_pos h2] at h ⊢
      obtain ⟨u, hu, hut⟩ := List.any_eq_true.mp h
      rw [Bool.and_eq_true] at hut
      exact List.mem_map.mpr
        ⟨u, List.mem_filter.mpr ⟨hu, hut.1⟩, (beq_iff_eq.mp hut.2).symm⟩
    · rw [if_neg h2] at h ⊢
      obtain ⟨p, hp, hpt⟩ := List.any_eq_true.mp h
      rw [Bool.and_eq_true] at hpt
      exact List.mem_map.mpr
        ⟨p, List.mem_filter.mpr ⟨hp, hpt.1⟩, (beq_iff_eq.mp hpt.2).symm⟩

/-! ### Arithmetic modulo m -/

theorem shift_mod (n x m : Nat) (hx : 1 ≤ x) (hm : 1 ≤ m) :
    (n % m + x + m - 1) % m = (n + x - 1) % m := by
  have e := Nat.mod_add_div n m
  have : n + x - 1 + m = (n % m + x + m - 1) + m * (n / m) := by
    generalize m * (n / m) = a at *
    omega
  rw [← Nat.add_mod_right (n + x - 1) m, this, Nat.mul_comm, Nat.add_mul_mod_self_right]

theorem shift_mod2 (n p m : Nat) (hp : 1 ≤ p) (hm : 1 ≤ m) :
    (n % m + p % m + m - 1) % m = (n + p - 1) % m := by
  have e := Nat.mod_add_div p m
  have : n % m + p + m - 1 = (n % m + p % m + m - 1) + m * (p / m) := by
    generalize m * (p / m) = a at *
    have : p % m < m := Nat.mod_lt _ (by omega)
    omega
  rw [← shift_mod n p m hp hm, this, Nat.mul_comm, Nat.add_mul_mod_self_right]

theorem gcd_mod_left (n m : Nat) : Nat.gcd (n % m) m = Nat.gcd n m := by
  rw [← Nat.gcd_rec, Nat.gcd_comm]

theorem dvd_of_dvd_mod {q n m : Nat} (hqm : q ∣ m) (h : q ∣ n % m) : q ∣ n := by
  have e := Nat.mod_add_div n m
  rw [← e]
  exact Nat.dvd_add h (Nat.dvd_trans hqm (Nat.dvd_mul_right m _))

theorem dvd_mod_of_dvd {q n m : Nat} (hqm : q ∣ m) (h : q ∣ n) : q ∣ n % m := by
  have e := Nat.mod_add_div n m
  have h2 : q ∣ m * (n / m) := Nat.dvd_trans hqm (Nat.dvd_mul_right m _)
  exact (Nat.dvd_add_right h2).mp (by rw [Nat.add_comm, e]; exact h)

/-- lpf n is its own least divisor: lpf (lpf n) = lpf n. -/
theorem lpf_lpf {n : Nat} (hn2 : 2 ≤ n) : lpf (lpf n) = lpf n := by
  obtain ⟨hd, h2, hmin⟩ := lpf_spec n hn2
  obtain ⟨hd', h2', hmin'⟩ := lpf_spec (lpf n) h2
  have a := hmin' (lpf n) h2 (Nat.dvd_refl _)
  have b := hmin (lpf (lpf n)) h2' (Nat.dvd_trans hd' hd)
  omega

/-! ### Theorem 2, inclusion half -/

/-- Every step from an admissible integer is an edge of E(m), for every m >= 1. -/
theorem edge_mem_E {m n : Nat} (hm : 1 ≤ m) (h : Inv n) : (n % m, step n % m) ∈ E m := by
  obtain ⟨h5, hodd, h3⟩ := h
  have hn2 : 2 ≤ n := by omega
  obtain ⟨hpd, hp2, hpmin⟩ := lpf_spec n hn2
  have hpo := lpf_odd hn2 hodd
  have hstep : step n % m = (n + lpf n - 1) % m := rfl
  apply mem_E (Nat.mod_lt _ (by omega))
  unfold edgeB
  have hnot : ¬ (m % 3 = 0 ∧ n % m % 3 = 1) := by
    rintro ⟨hm3, h1⟩
    rw [Nat.mod_mod_of_dvd n (Nat.dvd_of_mod_eq_zero hm3)] at h1
    omega
  rw [if_neg hnot]
  have hg : Nat.gcd (n % m) m = Nat.gcd n m := gcd_mod_left n m
  by_cases hg1 : Nat.gcd (n % m) m = 1
  · rw [if_pos hg1, List.any_eq_true]
    refine ⟨lpf n % m, List.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
    have hu : Nat.gcd (lpf n % m) m = 1 := by
      rw [gcd_mod_left]
      have d1 : Nat.gcd (lpf n) m ∣ Nat.gcd n m :=
        Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) hpd) (Nat.gcd_dvd_right _ _)
      rw [← hg, hg1] at d1
      exact Nat.dvd_one.mp d1
    simp only [hu, hstep, shift_mod2 n (lpf n) m (by omega) hm, beq_self_eq_true,
      Bool.and_self]
  · rw [if_neg hg1, List.any_eq_true]
    have hgpos : 0 < Nat.gcd (n % m) m := Nat.gcd_pos_of_pos_right _ (by omega)
    have hg2 : 2 ≤ Nat.gcd (n % m) m := by omega
    obtain ⟨hqd, hq2, _⟩ := lpf_spec _ hg2
    have hqm : lpf (Nat.gcd (n % m) m) ∣ m := Nat.dvd_trans hqd (Nat.gcd_dvd_right _ _)
    have hqn : lpf (Nat.gcd (n % m) m) ∣ n :=
      dvd_of_dvd_mod hqm (Nat.dvd_trans hqd (Nat.gcd_dvd_left _ _))
    have hle := hpmin _ hq2 hqn
    refine ⟨lpf n, List.mem_range.mpr (by omega), ?_⟩
    have ht : (step n % m == (n % m + lpf n + m - 1) % m) = true := by
      rw [hstep, shift_mod n (lpf n) m (by omega) hm]; exact beq_self_eq_true _
    rw [ht, Bool.and_true]
    by_cases hpq : lpf n = lpf (Nat.gcd (n % m) m)
    · rw [hpq]; simp
    · have hlt : lpf n < lpf (Nat.gcd (n % m) m) := by omega
      have hprime : isPrimeB (lpf n) = true := by
        unfold isPrimeB; rw [lpf_lpf hn2]; simp [hp2]
      have hpm : m % lpf n ≠ 0 := by
        intro h0
        have hpmd : lpf n ∣ m := Nat.dvd_of_mod_eq_zero h0
        have := (lpf_spec _ hg2).2.2 (lpf n) hp2
          (Nat.dvd_gcd (dvd_mod_of_dvd hpmd hpd) hpmd)
        omega
      have h3p : 3 ≤ lpf n := by omega
      simp [hprime, hpm, h3p]

/-! ### Windows of any length -/

/-- Walks with k + 1 edges in an edge list, as lists of k + 2 residues. -/
def walksAux (E : List (Nat × Nat)) : Nat → List (List Nat)
  | 0 => E.map fun e => [e.1, e.2]
  | k + 1 => E.flatMap fun e =>
      ((walksAux E k).filter fun w => w.head? == some e.2).map fun w => e.1 :: w

/-- The window of k + 1 consecutive states starting at n, reduced mod m. -/
def win (m n : Nat) : Nat → List Nat
  | 0 => [n % m]
  | k + 1 => n % m :: win m (step n) k

theorem win_head (m n k : Nat) : (win m n k).head? = some (n % m) := by
  cases k <;> rfl

/-- Along the orbit, `win m (c j) k` lists c j, c (j+1), ..., c (j+k) mod m. -/
theorem win_c (m j k : Nat) (hj : 1 ≤ j) : win m (c j) (k + 1) = c j % m :: win m (c (j + 1)) k := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rfl

theorem window_mem_aux {m : Nat} (hm : 1 ≤ m) :
    ∀ k n, Inv n → win m n (k + 1) ∈ walksAux (E m) k := by
  intro k
  induction k with
  | zero =>
    intro n h
    show [n % m, step n % m] ∈ (E m).map fun e => [e.1, e.2]
    exact List.mem_map.mpr ⟨_, edge_mem_E hm h, rfl⟩
  | succ k ih =>
    intro n h
    show n % m :: win m (step n) (k + 1) ∈ walksAux (E m) (k + 1)
    unfold walksAux
    rw [List.mem_flatMap]
    refine ⟨(n % m, step n % m), edge_mem_E hm h, ?_⟩
    rw [List.mem_map]
    refine ⟨win m (step n) (k + 1), List.mem_filter.mpr ⟨ih _ (step_inv h), ?_⟩, rfl⟩
    rw [win_head]; exact beq_self_eq_true _

/-- Upper bound for every window (proved-lean): for every modulus m >= 1, every k and every
j >= 1, the residues of c j, ..., c (j + k + 1) mod m form a walk with k + 1 edges in E(m). -/
theorem window_mem {m : Nat} (hm : 1 ≤ m) (k j : Nat) (hj : 1 ≤ j) :
    win m (c j) (k + 1) ∈ walksAux (E m) k := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  exact window_mem_aux hm k (s i) (s_inv i)

/-! ### A cheap distinctness test for kernel evaluation

`List.Nodup` decided directly in the kernel needs several GB for lists of a few hundred
pairs. `nodupB` compares natural-number codes instead; any coding works for soundness. -/

def nodupB : List Nat → Bool
  | [] => true
  | a :: l => !(l.contains a) && nodupB l

theorem nodupB_spec : ∀ l : List Nat, nodupB l = true → l.Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons a l ih =>
    intro h
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
    intro ha
    have : l.contains a = true := List.contains_iff_mem.mpr ha
    rw [h.1] at this; exact absurd this (by decide)

theorem nodup_of_code {α : Type} (f : α → Nat) {l : List α} (h : nodupB (l.map f) = true) :
    l.Nodup :=
  List.Pairwise.of_map f (fun _ _ hne e => hne (congrArg f e)) (nodupB_spec _ h)

/-- Codes for pairs and for walks (base 1000; residues here are below 1000). -/
def codeP (e : Nat × Nat) : Nat := e.1 * 1000 + e.2
def codeW (w : List Nat) : Nat := w.foldl (fun acc x => acc * 1000 + x) 0

/-! ### Sizes of the walk sets in Theorem 6 (rows with k edges use walksAux _ (k - 1)) -/

theorem row_3_1 : (walksAux (E 3) 0).length = 3 ∧ (walksAux (E 3) 0).Nodup :=
  ⟨by decide +kernel, nodup_of_code codeW (by decide +kernel)⟩
theorem row_3_2 : (walksAux (E 3) 1).length = 5 ∧ (walksAux (E 3) 1).Nodup :=
  ⟨by decide +kernel, nodup_of_code codeW (by decide +kernel)⟩
theorem row_3_3 : (walksAux (E 3) 2).length = 8 ∧ (walksAux (E 3) 2).Nodup :=
  ⟨by decide +kernel, nodup_of_code codeW (by decide +kernel)⟩
theorem row_5_1 : (walksAux (E 5) 0).length = 18 ∧ (walksAux (E 5) 0).Nodup :=
  ⟨by decide +kernel, nodup_of_code codeW (by decide +kernel)⟩
theorem row_7_1 : (walksAux (E 7) 0).length = 39 ∧ (walksAux (E 7) 0).Nodup :=
  ⟨by decide +kernel, nodup_of_code codeW (by decide +kernel)⟩
theorem row_9_1 : (walksAux (E 9) 0).length = 21 ∧ (walksAux (E 9) 0).Nodup :=
  ⟨by decide +kernel, nodup_of_code codeW (by decide +kernel)⟩
theorem row_9_2 : (walksAux (E 9) 1).length = 81 ∧ (walksAux (E 9) 1).Nodup :=
  ⟨by decide +kernel, nodup_of_code codeW (by decide +kernel)⟩
theorem row_11_1 : (walksAux (E 11) 0).length = 104 ∧ (walksAux (E 11) 0).Nodup :=
  ⟨by decide +kernel, nodup_of_code codeW (by decide +kernel)⟩
theorem row_13_1 : (walksAux (E 13) 0).length = 149 ∧ (walksAux (E 13) 0).Nodup :=
  ⟨by decide +kernel, nodup_of_code codeW (by decide +kernel)⟩
theorem row_15_1 : (walksAux (E 15) 0).length = 38 ∧ (walksAux (E 15) 0).Nodup :=
  ⟨by decide +kernel, nodup_of_code codeW (by decide +kernel)⟩
theorem row_15_2 : (walksAux (E 15) 1).length = 157 ∧ (walksAux (E 15) 1).Nodup :=
  ⟨by decide +kernel, nodup_of_code codeW (by decide +kernel)⟩
theorem row_21_1 : (walksAux (E 21) 0).length = 81 ∧ (walksAux (E 21) 0).Nodup :=
  ⟨by decide +kernel, nodup_of_code codeW (by decide +kernel)⟩
theorem row_27_1 : (walksAux (E 27) 0).length = 171 ∧ (walksAux (E 27) 0).Nodup :=
  ⟨by decide +kernel, nodup_of_code codeW (by decide +kernel)⟩

end RowlandMod15

namespace RowlandMod15

/-! ### Sizes of E(m) for the open k = 1 rows of STATUS.md (upper bounds, proved-lean) -/

theorem E33_size : (E 33).length = 214 ∧ (E 33).Nodup :=
  ⟨by decide +kernel, nodup_of_code codeP (by decide +kernel)⟩
theorem E39_size : (E 39).length = 305 ∧ (E 39).Nodup :=
  ⟨by decide +kernel, nodup_of_code codeP (by decide +kernel)⟩
theorem E45_size : (E 45).length = 306 ∧ (E 45).Nodup :=
  ⟨by decide +kernel, nodup_of_code codeP (by decide +kernel)⟩
/-- Theorem 4 of the paper: the Lean list E(105) has 1,198 entries. Its distinctness is not
kernel-evaluated (about 6 GB); checks/compare_edges.py finds no repeated pair [computed]. -/
theorem E105_length : (E 105).length = 1198 := by decide +kernel
end RowlandMod15

namespace RowlandMod15

/-! ### Theorem 7, upper bound: the 63 windows of length 2 mod 5 -/

/-- Walks with two edges in E(5) that avoid (0, 4, r) for r ≠ 1. -/
def T25 : List (List Nat) :=
  (walksAux (E 5) 1).filter fun w => !(w.head? == some 0 && w[1]? == some 4 && w[2]? != some 1)

theorem T25_size : (walksAux (E 5) 1).length = 66 ∧ T25.length = 63 ∧ T25.Nodup :=
  ⟨by decide +kernel, by decide +kernel, nodup_of_code codeW (by decide +kernel)⟩

/-- Upper bound of Theorem 7 (proved-lean): every mod 5 window of three consecutive states
lies in T25, a set of exactly 63 walks. -/
theorem theorem7_upper (j : Nat) (hj : 1 ≤ j) : win 5 (c j) 2 ∈ T25 := by
  have hw := window_mem (m := 5) (by decide) 1 j hj
  have h7 := theorem7 j hj
  unfold T25
  rw [List.mem_filter]
  refine ⟨hw, ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have e : win 5 (c (i + 1)) 2 = [c (i + 1) % 5, c (i + 2) % 5, c (i + 3) % 5] := rfl
  rw [e]
  by_cases h0 : c (i + 1) % 5 = 0 <;> by_cases h4 : c (i + 2) % 5 = 4 <;> simp_all

end RowlandMod15
