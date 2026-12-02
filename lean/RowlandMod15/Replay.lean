import RowlandMod15.Lucas
/-
T-0014, part 2: a Boolean checker for `certificate.json` and its soundness.

The Lucas certificates are stored in a binary tree (`CTree`); a factor entry (q, e, i)
names the certificate of q by its index i, found by `CTree.get` in O(log size) steps
(Braun layout: index 0 is the root, odd i goes left to (i - 1) / 2, even i >= 2 goes right
to i / 2 - 1). Soundness does not depend on the layout: any certificate reachable by `get`
has been checked by `treeOK`, and primality follows by strong induction on n, because
every referenced prime q is smaller than n.
-/
namespace RowlandMod15

/-- A Lucas certificate (n, a, factorization of n - 1). -/
abbrev Cert := Nat × Nat × List Fac

inductive CTree where
  | leaf : CTree
  | node : Cert → CTree → CTree → CTree

def CTree.get : CTree → Nat → Option Cert
  | .leaf, _ => none
  | .node x l r, i =>
    if i = 0 then some x else if i % 2 = 1 then l.get (i / 2) else r.get (i / 2 - 1)

/-- The factor q is 2, or the certificate at index i proves q. -/
def refOK (root : CTree) (f : Fac) : Bool :=
  f.1 == 2 || (match root.get f.2.2 with
    | some x => x.1 == f.1
    | none => false)

def certOK (root : CTree) (x : Cert) : Bool :=
  decide (2 ≤ x.1) && prodPow x.2.2 == x.1 - 1 &&
    x.2.2.all (fun f => refOK root f && decide (f.1 < x.1) &&
      powMod x.2.1 ((x.1 - 1) / f.1) x.1 != 1) &&
    powMod x.2.1 (x.1 - 1) x.1 == 1

def treeOK (root : CTree) : CTree → Bool
  | .leaf => true
  | .node x l r => certOK root x && treeOK root l && treeOK root r

theorem treeOK_get (root : CTree) :
    ∀ t : CTree, treeOK root t = true → ∀ i x, t.get i = some x → certOK root x = true := by
  intro t
  induction t with
  | leaf => intro _ i x h; simp [CTree.get] at h
  | node y l r ihl ihr =>
    intro ht i x hx
    simp only [treeOK, Bool.and_eq_true] at ht
    simp only [CTree.get] at hx
    split at hx
    · cases hx; exact ht.1.1
    · split at hx
      · exact ihl ht.1.2 _ _ hx
      · exact ihr ht.2 _ _ hx

/-- Every certificate reachable in a checked tree proves its number prime. -/
theorem tree_prime (root : CTree) (h : treeOK root root = true) :
    ∀ n i x, root.get i = some x → x.1 = n → Prime' n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i x hx hxn
    have hc := treeOK_get root root h i x hx
    simp only [certOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
      bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨⟨h2, hprod⟩, hfs⟩, hpow⟩ := hc
    subst hxn
    refine lucas h2 hprod ?_ (by rw [← powMod_eq]; exact hpow)
      (fun f hf => by rw [← powMod_eq]; exact (hfs f hf).2)
    intro f hf
    obtain ⟨⟨href, hlt⟩, _⟩ := hfs f hf
    simp only [refOK, Bool.or_eq_true, beq_iff_eq] at href
    rcases href with h2' | hget
    · rw [h2']; exact prime_two
    · split at hget
      · rename_i y hy
        simp only [beq_iff_eq] at hget
        exact ih f.1 (by omega) f.2.2 y hy hget
      · exact absurd hget (by decide)


/-! ### Decoding the packed certificate

Nothing below needs a proof: soundness only uses that whatever tree and step list the
decoder produces passes `treeOK` and `stepsOK`. -/

/-- Read `count` values; each is 8 bits giving its bit length L, then L bits. -/
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | count + 1, x =>
    let len := x % 256
    (x / 256 % 2 ^ len) :: unpack count (x / 256 / 2 ^ len)

def unpackAll : List (Nat × Nat) → List Nat
  | [] => []
  | (count, x) :: rest => unpack count x ++ unpackAll rest

def readFacs : Nat → List Nat → List Fac × List Nat
  | 0, l => ([], l)
  | k + 1, q :: e :: i :: l =>
    match readFacs k l with
    | (fs, r) => ((q, e, i) :: fs, r)
  | _ + 1, _ => ([], [])

def parseCerts : Nat → List Nat → List Cert
  | 0, _ => []
  | fuel + 1, n :: a :: k :: l =>
    match readFacs k l with
    | (fs, r) => (n, a, fs) :: parseCerts fuel r
  | _ + 1, _ => []

def everyOther {α : Type} : List α → List α
  | x :: _ :: xs => x :: everyOther xs
  | [x] => [x]
  | [] => []

/-- Element i of the list ends up at index i of the tree, in the layout of `CTree.get`. -/
def buildTree : Nat → List Cert → CTree
  | 0, _ => .leaf
  | _ + 1, [] => .leaf
  | fuel + 1, x :: xs => .node x (buildTree fuel (everyOther xs)) (buildTree fuel (everyOther xs.tail))

/-! ### Steps of the orbit -/

/-- A step certificate: a small least prime factor checked by trial division, or a
factorization into certified primes. -/
inductive PStep where
  | small : Nat → PStep
  | fac : List Fac → PStep

def PStep.p : PStep → Nat
  | .small p => p
  | .fac fs => minQ fs


def parseSteps : Nat → List Nat → List PStep
  | 0, _ => []
  | fuel + 1, 0 :: p :: l => .small p :: parseSteps fuel l
  | fuel + 1, 1 :: k :: l =>
    match readFacs k l with
    | (fs, r) => .fac fs :: parseSteps fuel r
  | _ + 1, _ => []

/-- No d with lo <= d < lo + fuel divides c. -/
def noDivFrom (c : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | lo, fuel + 1 => c % lo != 0 && noDivFrom c (lo + 1) fuel

theorem noDivFrom_spec (c : Nat) : ∀ fuel lo, noDivFrom c lo fuel = true →
    ∀ d, lo ≤ d → d < lo + fuel → c % d ≠ 0 := by
  intro fuel
  induction fuel with
  | zero => intro lo _ d h1 h2; omega
  | succ fuel ih =>
    intro lo h d h1 h2
    simp only [noDivFrom, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    by_cases hd : d = lo
    · subst hd; exact h.1
    · exact ih (lo + 1) h.2 d (by omega) (by omega)

def stepOK (root : CTree) (c : Nat) : PStep → Bool
  | .small p => decide (2 ≤ p) && c % p == 0 && noDivFrom c 2 (p - 2)
  | .fac fs => decide (2 ≤ c) && !fs.isEmpty && prodPow fs == c &&
      fs.all (fun f => refOK root f && decide (1 ≤ f.2.1))

theorem stepOK_lpf (root : CTree) (hroot : treeOK root root = true) (c : Nat) (hc : 2 ≤ c) :
    ∀ st, stepOK root c st = true → lpf c = st.p := by
  intro st h
  cases st with
  | small p =>
    simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hp2, hdiv⟩, hno⟩ := h
    obtain ⟨hdvd, h2, hmin⟩ := lpf_spec c hc
    have hle := hmin p hp2 (Nat.dvd_of_mod_eq_zero hdiv)
    have hge : p ≤ lpf c := by
      apply Classical.byContradiction
      intro hlt
      exact noDivFrom_spec c _ 2 hno (lpf c) h2 (by omega) (Nat.mod_eq_zero_of_dvd hdvd)
    show lpf c = p
    omega
  | fac fs =>
    simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, List.all_eq_true] at h
    obtain ⟨⟨⟨_, hne⟩, hprod⟩, hfs⟩ := h
    refine lpf_of_fac hc hprod hne (fun f hf => ⟨?_, (hfs f hf).2⟩)
    have href := (hfs f hf).1
    simp only [refOK, Bool.or_eq_true, beq_iff_eq] at href
    rcases href with h2' | hget
    · rw [h2']; exact prime_two
    · split at hget
      · rename_i y hy
        simp only [beq_iff_eq] at hget
        exact tree_prime root hroot f.1 _ y hy hget
      · exact absurd hget (by decide)

def stepsOK (root : CTree) : Nat → List PStep → Bool
  | _, [] => true
  | c, st :: rest => decide (2 ≤ c) && stepOK root c st && stepsOK root (c + st.p - 1) rest

/-- The states produced by the certificate, starting from c. -/
def states : Nat → List PStep → List Nat
  | c, [] => [c]
  | c, st :: rest => c :: states (c + st.p - 1) rest

theorem states_length : ∀ c (sts : List PStep), (states c sts).length = sts.length + 1 := by
  intro c sts
  induction sts generalizing c with
  | nil => rfl
  | cons st rest ih => simp [states, ih]

/-- If the certificate checks, its i-th state is s (j + i), where s j = c. -/
theorem states_eq (root : CTree) (hroot : treeOK root root = true) :
    ∀ (sts : List PStep) c j, s j = c → stepsOK root c sts = true →
      ∀ i, i ≤ sts.length → (states c sts).getD i 0 = s (j + i) := by
  intro sts
  induction sts with
  | nil =>
    intro c j hj _ i hi
    have : i = 0 := by simp at hi; omega
    subst this; simp [states, hj]
  | cons st rest ih =>
    intro c j hj h i hi
    simp only [stepsOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hc, hst⟩, hrest⟩ := h
    cases i with
    | zero => simp [states, hj]
    | succ i =>
      have hnext : s (j + 1) = c + st.p - 1 := by
        show step (s j) = _
        rw [hj, ← stepOK_lpf root hroot c hc st hst]; rfl
      have := ih (c + st.p - 1) (j + 1) hnext hrest i (by simp at hi; omega)
      simp only [states, List.getD_cons_succ]
      rw [this, Nat.add_assoc, Nat.add_comm 1 i]


/-! ### Splitting the checks into several kernel declarations

Each `decide +kernel` keeps its evaluation cache until the declaration is done, so the
checks are split: the tree into its nodes above depth d and its subtrees at depth d, the
steps into segments. -/

def treeOKTop (root : CTree) : Nat → CTree → Bool
  | 0, _ => true
  | _ + 1, .leaf => true
  | d + 1, .node x l r => certOK root x && treeOKTop root d l && treeOKTop root d r

def subtrees : Nat → CTree → List CTree
  | 0, t => [t]
  | _ + 1, .leaf => []
  | d + 1, .node _ l r => subtrees d l ++ subtrees d r

theorem treeOK_of_parts (root : CTree) : ∀ d t, treeOKTop root d t = true →
    (∀ u ∈ subtrees d t, treeOK root u = true) → treeOK root t = true := by
  intro d
  induction d with
  | zero => intro t _ h; exact h t (by simp [subtrees])
  | succ d ih =>
    intro t ht hs
    cases t with
    | leaf => rfl
    | node x l r =>
      simp only [treeOKTop, Bool.and_eq_true] at ht
      simp only [treeOK, Bool.and_eq_true]
      refine ⟨⟨ht.1.1, ih l ht.1.2 (fun u hu => hs u ?_)⟩, ih r ht.2 (fun u hu => hs u ?_)⟩
      · simp [subtrees, hu]
      · simp [subtrees, hu]

/-- The last state reached from c. -/
def lastState : Nat → List PStep → Nat
  | c, [] => c
  | c, st :: rest => lastState (c + st.p - 1) rest

theorem stepsOK_append (root : CTree) : ∀ (l1 l2 : List PStep) c,
    stepsOK root c l1 = true → stepsOK root (lastState c l1) l2 = true →
      stepsOK root c (l1 ++ l2) = true := by
  intro l1
  induction l1 with
  | nil => intro l2 c _ h; exact h
  | cons st rest ih =>
    intro l2 c h1 h2
    simp only [stepsOK, Bool.and_eq_true, List.cons_append] at h1 ⊢
    exact ⟨h1.1, ih l2 _ h1.2 h2⟩

theorem stepsOK_split (root : CTree) (l : List PStep) (c n : Nat)
    (h1 : stepsOK root c (l.take n) = true)
    (h2 : stepsOK root (lastState c (l.take n)) (l.drop n) = true) :
    stepsOK root c l = true := by
  have := stepsOK_append root (l.take n) (l.drop n) c h1 h2
  rwa [List.take_append_drop] at this

def seg (L : List PStep) (k : Nat) : List PStep := (L.drop (1000 * k)).take 1000

theorem stepsOK_of_segs (root : CTree) (L : List PStep) (hlen : L.length ≤ 3000)
    (h0 : stepsOK root 5 (seg L 0) = true)
    (h1 : stepsOK root (lastState 5 (seg L 0)) (seg L 1) = true)
    (h2 : stepsOK root (lastState (lastState 5 (seg L 0)) (seg L 1)) (seg L 2) = true) :
    stepsOK root 5 L = true := by
  have e0 : seg L 0 = L.take 1000 := by simp [seg]
  have e1 : seg L 1 = (L.drop 1000).take 1000 := by simp [seg]
  have e2 : seg L 2 = (L.drop 1000).drop 1000 := by
    simp only [seg, List.drop_drop, Nat.reduceMul, Nat.reduceAdd]
    apply List.take_of_length_le
    simp only [List.length_drop]
    omega
  rw [e0] at h0 h1 h2
  rw [e1] at h1 h2
  rw [e2] at h2
  exact stepsOK_split root L 5 1000 h0 (stepsOK_split root _ _ 1000 h1 h2)

theorem getD_of_mem {α : Type} (l : List α) (d : α) (i : Nat) (hi : i < l.length) :
    l[i] = l.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

/-! ### Windows of three residues -/

def windows3 : List Nat → List (Nat × Nat × Nat)
  | a :: b :: d :: rest => (a, b, d) :: windows3 (b :: d :: rest)
  | _ => []

theorem windows3_mem : ∀ (l : List Nat) (t : Nat × Nat × Nat), t ∈ windows3 l →
    ∃ i, i + 2 < l.length ∧ t = (l.getD i 0, l.getD (i + 1) 0, l.getD (i + 2) 0) := by
  intro l
  induction l with
  | nil => intro t h; simp [windows3] at h
  | cons a l ih =>
    intro t h
    match l, ih, h with
    | [], _, h => simp [windows3] at h
    | [_], _, h => simp [windows3] at h
    | b :: d :: rest, ih, h =>
      simp only [windows3, List.mem_cons] at h
      rcases h with h | h
      · exact ⟨0, by simp, by simp [h]⟩
      · obtain ⟨i, hi, ht⟩ := ih t (by simpa [windows3] using h)
        exact ⟨i + 1, by simp at hi ⊢; omega, by simpa using ht⟩

end RowlandMod15

namespace RowlandMod15

/-- The window of three entries starting at index i (zeros past the end). -/
def window3 (R : List Nat) (i : Nat) : Nat × Nat × Nat :=
  match R.drop i with
  | a :: b :: d :: _ => (a, b, d)
  | _ => (0, 0, 0)

theorem window3_eq (R : List Nat) (i : Nat) (hi : i + 2 < R.length) :
    window3 R i = (R.getD i 0, R.getD (i + 1) 0, R.getD (i + 2) 0) := by
  induction R generalizing i with
  | nil => simp at hi
  | cons x R ih =>
    cases i with
    | zero =>
      match R, hi with
      | b :: d :: rest, _ => simp [window3]
      | [], h => simp at h
      | [_], h => simp at h
    | succ i =>
      have := ih i (by simp at hi; omega)
      simp only [window3, List.drop_succ_cons] at this ⊢
      simpa using this

/-- Each target triple t, paired with a claimed index i, is the window at i. -/
def witnessOK (R : List Nat) (n : Nat) : List (Nat × Nat × Nat) → List Nat → Bool
  | [], _ => true
  | t :: ts, i :: is => decide (i + 2 < n) && window3 R i == t && witnessOK R n ts is
  | _ :: _, [] => false

theorem witnessOK_sound {n : Nat} (R : List Nat) (hR : R.length = n) :
    ∀ ts is, witnessOK R n ts is = true → ∀ t ∈ ts,
      ∃ i, i + 2 < R.length ∧ t = (R.getD i 0, R.getD (i + 1) 0, R.getD (i + 2) 0) := by
  intro ts
  induction ts with
  | nil => intro _ _ t ht; simp at ht
  | cons u ts ih =>
    intro is h t ht
    cases is with
    | nil => simp [witnessOK] at h
    | cons i is =>
      simp only [witnessOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases List.mem_cons.mp ht with h1 | h1
      · subst h1
        refine ⟨i, by omega, ?_⟩
        rw [← h.1.2, window3_eq R i (by omega)]
      · exact ih is h.2 t h1

end RowlandMod15
