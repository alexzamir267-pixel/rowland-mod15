import RowlandMod15.General
/-
T-0011: the sharpened upper bounds of T-0003 (families/sharpen_mod3.py) for moduli
prime to 3. Windows mod m are projections of windows mod 3m, so they lie in the
projection P_k(m) of the walks in E(3m).
-/
namespace RowlandMod15

/-- A window mod m is the reduction mod m of the same window mod a multiple of m. -/
theorem win_proj {m M : Nat} (h : m ∣ M) : ∀ k n, win m n k = (win M n k).map (· % m) := by
  intro k
  induction k with
  | zero => intro n; simp [win, Nat.mod_mod_of_dvd n h]
  | succ k ih => intro n; simp [win, Nat.mod_mod_of_dvd n h, ih]

/-- Walks with k + 1 edges in E(3m), reduced mod m (with repeats). -/
def Praw (m k : Nat) : List (List Nat) := (walksAux (E (3 * m)) k).map fun w => w.map (· % m)

/-- The projected candidate set P_{k+1}(m) without repeats. -/
def P (m k : Nat) : List (List Nat) := (Praw m k).eraseDups

/-- Every window of k + 2 consecutive states mod m lies in Praw m k (proved-lean). -/
theorem window_mem_Praw {m : Nat} (hm : 1 ≤ m) (k j : Nat) (hj : 1 ≤ j) :
    win m (c j) (k + 1) ∈ Praw m k := by
  rw [win_proj (Nat.dvd_mul_left m 3)]
  exact List.mem_map.mpr ⟨_, window_mem (by omega) k j hj, rfl⟩

/-- Upper bound of the (7, 2) row (proved-lean): every mod 7 window of three consecutive
states lies in Praw 7 1, the reduction mod 7 of the 505 two-edge walks in E(21). The number
of distinct elements of Praw 7 1, 214 (against |W_2(7)| = 219), is computed by
checks/compare_sharpen.py, which compares `P 7 1` with families/sharpen_mod3.py; it is not
kernel-evaluated, since deduplication in the kernel needs more than 5 GB. -/
theorem row_7_2_upper (j : Nat) (hj : 1 ≤ j) : win 7 (c j) 2 ∈ Praw 7 1 :=
  window_mem_Praw (by decide) 1 j hj

/-- The same argument for m = 5 (63 distinct elements, computed) bounds the windows of
Theorem 7 independently of `theorem7`. -/
theorem row_5_2_upper (j : Nat) (hj : 1 ≤ j) : win 5 (c j) 2 ∈ Praw 5 1 :=
  window_mem_Praw (by decide) 1 j hj

theorem Praw_sizes : (Praw 5 1).length = 157 ∧ (Praw 7 1).length = 505 := by decide +kernel

end RowlandMod15
