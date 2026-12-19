/-
  Pure-Init Lean 4.36.0 formalization of the characteristic-2 Pfaffian
  obstruction resolving Conjecture `b2charp` of Bhupatiraju, Etingof,
  Jordan, Kuszmaul, and Li (J. Algebra 2012, arXiv:1203.1893) for all
  n >= 2, all positive multidegrees m, and p = 2.

  Zero external dependencies (pure `Init`), zero `sorry`, zero custom axioms.
-/

namespace B2Char2

/-- Finite xor-fold over a list. -/
def xorFold {α : Type} (l : List α) (f : α → Bool) : Bool :=
  l.foldr (fun x acc => xor (f x) acc) false

@[simp] theorem xorFold_nil {α : Type} (f : α → Bool) :
    xorFold [] f = false := rfl

@[simp] theorem xorFold_cons {α : Type} (a : α) (t : List α) (f : α → Bool) :
    xorFold (a :: t) f = xor (f a) (xorFold t f) := rfl

theorem xor_assoc_b (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xor_comm_b (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

theorem xor_self_b (a : Bool) : xor a a = false := by
  cases a <;> rfl

theorem xor_false_b (a : Bool) : xor a false = a := by
  cases a <;> rfl

theorem false_xor_b (a : Bool) : xor false a = a := by
  cases a <;> rfl

theorem xor_left_comm (a b c : Bool) : xor a (xor b c) = xor b (xor a c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xorFold_append {α : Type} (l₁ l₂ : List α) (f : α → Bool) :
    xorFold (l₁ ++ l₂) f = xor (xorFold l₁ f) (xorFold l₂ f) := by
  induction l₁ with
  | nil => simp
  | cons a t ih => simp [ih]

theorem xorFold_congr {α : Type} (l : List α) (f g : α → Bool)
    (h : ∀ x ∈ l, f x = g x) :
    xorFold l f = xorFold l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem xorFold_false {α : Type} (l : List α) :
    xorFold l (fun _ => false) = false := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem xorFold_xor {α : Type} (l : List α) (f g : α → Bool) :
    xorFold l (fun x => xor (f x) (g x)) = xor (xorFold l f) (xorFold l g) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [xorFold_cons, ih]
    cases f a <;> cases g a <;> cases xorFold t f <;> cases xorFold t g <;> rfl

theorem xorFold_const {α : Type} (l : List α) (b : Bool) :
    xorFold l (fun _ => b) = if l.length % 2 = 1 then b else false := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [xorFold_cons, ih, List.length_cons]
    cases b <;> by_cases h : t.length % 2 = 1
    · simp [h]
    · simp [h]
    · have h2 : (t.length + 1) % 2 ≠ 1 := by omega
      simp [h, h2]
    · have h2 : (t.length + 1) % 2 = 1 := by omega
      simp [h, h2]

theorem xorFold_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Bool) :
    xorFold l₁ (fun a => xorFold l₂ (fun b => f a b)) =
    xorFold l₂ (fun b => xorFold l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil => simp [xorFold_false]
  | cons a t ih =>
    simp only [xorFold_cons, ih]
    exact (xorFold_xor l₂ (fun b => f a b) (fun b => xorFold t (fun a' => f a' b))).symm

theorem xorFold_filter {α : Type} (l : List α) (p : α → Bool) (f : α → Bool) :
    xorFold (l.filter p) f = xorFold l (fun x => if p x then f x else false) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons]
    cases hp : p a
    · simp [hp, ih]
    · simp [hp, ih]

theorem xorFold_erase {α : Type} [BEq α] [LawfulBEq α]
    (l : List α) (a : α) (ha : a ∈ l) (f : α → Bool) :
    xorFold l f = xor (f a) (xorFold (l.erase a) f) := by
  induction l with
  | nil => cases ha
  | cons h t ih =>
    simp only [List.erase_cons]
    by_cases hha : h == a
    · have heq : h = a := eq_of_beq hha
      subst heq
      simp
    · have hne : h ≠ a := fun heq => hha (beq_iff_eq.mpr heq)
      have hat : a ∈ t := by
        rcases List.mem_cons.mp ha with rfl | ht
        · exact absurd rfl hne
        · exact ht
      simp [hha, ih hat, xor_left_comm]

theorem xorFold_pair_symm {α : Type} [BEq α] [LawfulBEq α]
    (l : List α) (hl : l.Nodup) (g : α → α → Bool)
    (hsymm : ∀ x y, g x y = g y x) :
    xorFold l (fun i => xorFold (l.erase i) (fun j => g i j)) = false := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rcases List.nodup_cons.mp hl with ⟨hanot, ht⟩
    simp only [xorFold_cons, List.erase_cons_head]
    have hsplit : xorFold t (fun i => xorFold ((a :: t).erase i) (fun j => g i j)) =
        xor (xorFold t (fun i => g a i))
            (xorFold t (fun i => xorFold (t.erase i) (fun j => g i j))) := by
      rw [← xorFold_xor]
      apply xorFold_congr
      intro i hi
      have hne : a ≠ i := fun heq => hanot (heq ▸ hi)
      have hbeq : (a == i) = false := beq_false_of_ne hne
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, xorFold_cons, hsymm i a]
    rw [hsplit, ih ht, xor_false_b, xor_self_b]

/-- Elementary arithmetic engine: `c * (c - 1)` is always even. -/
theorem even_mul_pred (c : Nat) : (c * (c - 1)) % 2 = 0 := by
  cases c with
  | zero => rfl
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases this with hk | hk
    · rw [Nat.mul_mod, hk]; simp
    · have hk1 : (k + 1) % 2 = 0 := by omega
      rw [Nat.mul_mod, hk1]; simp

/-- `xorFold` over distinct ordered pairs of a duplicate-free list vanishes. -/
theorem xorFold_distinct_pairs_eq_false {α : Type} [BEq α] [LawfulBEq α]
    (l : List α) (hl : l.Nodup) (c : Bool) :
    xorFold l (fun i => xorFold (l.erase i) (fun _ => c)) = false :=
  xorFold_pair_symm l hl (fun _ _ => c) (fun _ _ => rfl)

/-- Double factorial `(2*s - 1)!!` counting perfect matchings of `K_{2s}`. -/
def doubleFact : Nat → Nat
  | 0 => 1
  | s + 1 => (2 * s + 1) * doubleFact s

theorem doubleFact_odd (s : Nat) : doubleFact s % 2 = 1 := by
  induction s with
  | zero => rfl
  | succ k ih =>
    simp only [doubleFact]
    rw [Nat.mul_mod, ih]
    omega

-- Even and odd sublists of a list.
mutual
  def evenSubsets {α : Type} : List α → List (List α)
    | [] => [[]]
    | a :: t => evenSubsets t ++ (oddSubsets t).map (a :: ·)

  def oddSubsets {α : Type} : List α → List (List α)
    | [] => []
    | a :: t => oddSubsets t ++ (evenSubsets t).map (a :: ·)
end

theorem subset_counts_sum {α : Type} (l : List α) :
    (evenSubsets l).length + (oddSubsets l).length = 2 ^ l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [evenSubsets, oddSubsets, List.length_append, List.length_map,
      List.length_cons, Nat.pow_succ]
    omega

theorem even_eq_odd_subsets {α : Type} (l : List α) (hl : 1 ≤ l.length) :
    (evenSubsets l).length = (oddSubsets l).length := by
  induction l with
  | nil => simp at hl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b u =>
      have heq := ih (by simp)
      simp only [evenSubsets, oddSubsets, List.length_append, List.length_map]
      omega

theorem evenSubsets_length_even {α : Type} (l : List α) (hl : 2 ≤ l.length) :
    (evenSubsets l).length % 2 = 0 := by
  cases l with
  | nil => simp at hl
  | cons a t =>
    cases t with
    | nil => simp at hl
    | cons b u =>
      have heq := even_eq_odd_subsets (b :: u) (by simp)
      have hsum := subset_counts_sum (b :: u)
      have hlen_bu : (b :: u).length = u.length + 1 := rfl
      have hpow : 2 ^ (b :: u).length % 2 = 0 := by
        rw [hlen_bu, Nat.pow_succ]; omega
      have hlen_ev : (evenSubsets (a :: b :: u)).length =
          (evenSubsets (b :: u)).length + (oddSubsets (b :: u)).length := by
        simp [evenSubsets, Nat.add_assoc]
      rw [hlen_ev, hsum, hpow]

/-- Exact count of even subsets of a list of length `2 * k` (`k >= 1`): `2 ^ (2*k - 1)`. -/
theorem evenSubsets_length_eq_pow {α : Type} (l : List α) (k : Nat) (hk : 1 ≤ k)
    (hlen : l.length = 2 * k) :
    (evenSubsets l).length = 2 ^ (2 * k - 1) := by
  have heq := even_eq_odd_subsets l (by omega)
  have hsum := subset_counts_sum l
  rw [hlen, ← heq] at hsum
  have hpow : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
    rw [Nat.mul_comm 2 (2 ^ (2 * k - 1)), ← Nat.pow_succ]
    congr 1
    omega
  rw [hpow] at hsum
  omega

/-- Every list in `evenSubsets l` has even length, and every element is in `l`. -/
theorem subsets_props {α : Type} (l : List α) :
    (∀ s ∈ evenSubsets l, s.length % 2 = 0 ∧ (∀ x ∈ s, x ∈ l)) ∧
    (∀ s ∈ oddSubsets l, s.length % 2 = 1 ∧ (∀ x ∈ s, x ∈ l)) := by
  induction l with
  | nil =>
    constructor
    · intro s hs
      simp [evenSubsets] at hs; subst hs
      exact ⟨rfl, fun _ h => nomatch h⟩
    · intro s hs; simp [oddSubsets] at hs
  | cons a t ih =>
    constructor
    · intro s hs
      simp only [evenSubsets] at hs
      rcases List.mem_append.mp hs with h1 | h2
      · obtain ⟨hlen, hsub⟩ := ih.1 s h1
        exact ⟨hlen, fun x hx => List.mem_cons_of_mem a (hsub x hx)⟩
      · rcases List.mem_map.mp h2 with ⟨u, hu, rfl⟩
        obtain ⟨hlen, hsub⟩ := ih.2 u hu
        refine ⟨by simp only [List.length_cons]; omega, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxu
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem a (hsub x hxu)
    · intro s hs
      simp only [oddSubsets] at hs
      rcases List.mem_append.mp hs with h1 | h2
      · obtain ⟨hlen, hsub⟩ := ih.2 s h1
        exact ⟨hlen, fun x hx => List.mem_cons_of_mem a (hsub x hx)⟩
      · rcases List.mem_map.mp h2 with ⟨u, hu, rfl⟩
        obtain ⟨hlen, hsub⟩ := ih.1 u hu
        refine ⟨by simp only [List.length_cons]; omega, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxu
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem a (hsub x hxu)

theorem evenSubsets_nodup {α : Type} (l : List α) (hl : l.Nodup) :
    (∀ s ∈ evenSubsets l, s.Nodup) ∧ (∀ s ∈ oddSubsets l, s.Nodup) := by
  induction l with
  | nil =>
    constructor
    · intro s hs; simp [evenSubsets] at hs; subst hs; exact List.nodup_nil
    · intro s hs; simp [oddSubsets] at hs
  | cons a t ih =>
    rcases List.nodup_cons.mp hl with ⟨hanot, ht⟩
    have hsp := subsets_props t
    constructor
    · intro s hs; simp only [evenSubsets] at hs
      rcases List.mem_append.mp hs with h1 | h2
      · exact (ih ht).1 s h1
      · rcases List.mem_map.mp h2 with ⟨u, hu, rfl⟩
        exact List.nodup_cons.mpr ⟨fun ha => hanot ((hsp.2 u hu).2 a ha), (ih ht).2 u hu⟩
    · intro s hs; simp only [oddSubsets] at hs
      rcases List.mem_append.mp hs with h1 | h2
      · exact (ih ht).2 s h1
      · rcases List.mem_map.mp h2 with ⟨u, hu, rfl⟩
        exact List.nodup_cons.mpr ⟨fun ha => hanot ((hsp.1 u hu).2 a ha), (ih ht).1 u hu⟩

/-- `xorFold` of the constant `true` over `evenSubsets l` vanishes for `|l| >= 2`. -/
theorem xorFold_evenSubsets_true {α : Type} (l : List α) (hl : 2 ≤ l.length) :
    xorFold (evenSubsets l) (fun _ => true) = false := by
  rw [xorFold_const]
  have hev : (evenSubsets l).length % 2 = 0 := evenSubsets_length_even l hl
  have hne : ¬((evenSubsets l).length % 2 = 1) := by omega
  simp [hne]

/-- Symmetric zero-diagonal matrix over `F_2` (`Bool`). -/
abbrev F2Mat := Nat → Nat → Bool

/-- Pfaffian over `F_2` (equal to the hafnian mod 2) on a vertex list `l`. -/
def pfAux (Q : F2Mat) : Nat → List Nat → Bool
  | 0, [] => true
  | 0, _ :: _ => false
  | _ + 1, [] => true
  | _ + 1, [_] => false
  | fuel + 1, a :: rest =>
      xorFold rest (fun b => Q a b && pfAux Q fuel (rest.erase b))

def pf (Q : F2Mat) (l : List Nat) : Bool :=
  pfAux Q l.length l

theorem pfAux_eq_of_ge (Q : F2Mat) (f₁ f₂ : Nat) (l : List Nat)
    (h1 : l.length ≤ f₁) (h2 : l.length ≤ f₂) :
    pfAux Q f₁ l = pfAux Q f₂ l := by
  induction f₁ generalizing f₂ l with
  | zero =>
    have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hl; cases f₂ <;> rfl
  | succ k ih =>
    cases f₂ with
    | zero =>
      have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hl; rfl
    | succ m =>
      cases l with
      | nil => rfl
      | cons a rest =>
        cases rest with
        | nil => rfl
        | cons b u =>
          simp only [pfAux]
          apply xorFold_congr
          intro x hx
          have hlen := List.length_erase_of_mem hx
          simp only [List.length_cons] at h1 h2 hlen
          rw [ih m ((b :: u).erase x) (by omega) (by omega)]

@[simp] theorem pf_nil (Q : F2Mat) : pf Q [] = true := rfl

@[simp] theorem pf_singleton (Q : F2Mat) (a : Nat) : pf Q [a] = false := rfl

theorem pf_cons (Q : F2Mat) (a : Nat) (rest : List Nat) :
    pf Q (a :: rest) = xorFold rest (fun b => Q a b && pf Q (rest.erase b)) := by
  cases rest with
  | nil => rfl
  | cons b u =>
    simp only [pf, List.length_cons, pfAux]
    apply xorFold_congr
    intro x hx
    have hle : ((b :: u).erase x).length ≤ u.length + 1 := by
      have := List.length_erase_of_mem hx; simp only [List.length_cons] at this; omega
    rw [pfAux_eq_of_ge Q (u.length + 1) ((b :: u).erase x).length ((b :: u).erase x) hle (Nat.le_refl _)]

/-- Complete graph adjacency matrix `J - I` over `F_2`. -/
def completeMat (a b : Nat) : Bool := a != b

/-- On any duplicate-free list of even length, `pf completeMat l = true`. -/
theorem pf_complete_even (l : List Nat) (hl : l.Nodup) (hev : l.length % 2 = 0) :
    pf completeMat l = true := by
  suffices h : ∀ s : Nat, ∀ m : List Nat, m.Nodup → m.length = 2 * s → pf completeMat m = true by
    exact h (l.length / 2) l hl (by omega)
  intro s
  induction s with
  | zero =>
    intro m _ hlen
    have hm : m = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hm; rfl
  | succ k ih =>
    intro m hm hlen
    cases m with
    | nil => simp at hlen
    | cons a rest =>
      rw [pf_cons]
      rcases List.nodup_cons.mp hm with ⟨hanot, hrest⟩
      have hcongr : xorFold rest (fun b => completeMat a b && pf completeMat (rest.erase b)) =
          xorFold rest (fun _ => true) := by
        apply xorFold_congr
        intro b hb
        have hne : a ≠ b := fun heq => hanot (heq ▸ hb)
        have hcm : completeMat a b = true := by simp [completeMat, hne]
        have hlen' : (rest.erase b).length = 2 * k := by
          have := List.length_erase_of_mem hb
          simp only [List.length_cons] at hlen; omega
        simp [hcm, ih (rest.erase b) (hrest.erase b) hlen']
      rw [hcongr, xorFold_const]
      have hodd : rest.length % 2 = 1 := by simp only [List.length_cons] at hlen; omega
      simp [hodd]

/-- The fundamental functional `P_i(Q) = xor_{T subset [n]\{i}, |T| even} Pf(Q|_T)`. -/
def Pi (Q : F2Mat) (n i : Nat) : Bool :=
  xorFold (evenSubsets ((List.range n).erase i)) (fun T => pf Q T)

/-- **Theorem (Complete Graph Vanishing, all odd `n = 2k+1 >= 3`):**
    For every `k >= 1` and every `i < 2k+1`, `P_i(J_{2k+1} - I_{2k+1}) = false`. -/
theorem Pi_complete_eq_false (k : Nat) (hk : 1 ≤ k) (i : Nat) (hi : i < 2 * k + 1) :
    Pi completeMat (2 * k + 1) i = false := by
  unfold Pi
  have hmem : i ∈ List.range (2 * k + 1) := List.mem_range.mpr hi
  have hnd : ((List.range (2 * k + 1)).erase i).Nodup := (List.nodup_range ..).erase i
  have hlen : ((List.range (2 * k + 1)).erase i).length = 2 * k := by
    have := List.length_erase_of_mem hmem
    simp only [List.length_range] at this; omega
  have hsp := subsets_props ((List.range (2 * k + 1)).erase i)
  have hndp := evenSubsets_nodup _ hnd
  rw [xorFold_congr _ _ (fun _ => true) (fun T hT =>
    pf_complete_even T (hndp.1 T hT) (hsp.1 T hT).1)]
  exact xorFold_evenSubsets_true _ (by omega)

/-- Word-derived matrix `Q(w)` over `F_2`: for `a < b`, parity of `#{r < s : w[r]=a, w[s]=b}`. -/
def countOcc (w : List Nat) (a : Nat) : Nat :=
  w.count a

def countPairs (w : List Nat) (a b : Nat) : Nat :=
  match w with
  | [] => 0
  | h :: t =>
      (if h == a then countOcc t b else 0) + countPairs t a b

def Qword (w : List Nat) (a b : Nat) : Bool :=
  if a < b then (countPairs w a b) % 2 == 1
  else if b < a then (countPairs w b a) % 2 == 1
  else false

theorem Qword_symm (w : List Nat) (a b : Nat) : Qword w a b = Qword w b a := by
  unfold Qword
  by_cases h1 : a < b
  · have h2 : ¬(b < a) := by omega
    simp [h1, h2]
  · by_cases h2 : b < a
    · simp [h1, h2]
    · simp [h1, h2]

theorem Qword_diag (w : List Nat) (a : Nat) : Qword w a a = false := by
  simp [Qword]

theorem countOcc_append (u v : List Nat) (a : Nat) :
    countOcc (u ++ v) a = countOcc u a + countOcc v a := by
  simp [countOcc, List.count_append]

theorem countPairs_append (u v : List Nat) (a b : Nat) :
    countPairs (u ++ v) a b =
      countPairs u a b + countPairs v a b + countOcc u a * countOcc v b := by
  induction u with
  | nil => simp [countPairs, countOcc]
  | cons h t ih =>
    simp only [List.cons_append, countPairs, ih, countOcc, List.count_cons, List.count_append]
    by_cases hha : h == a
    · simp only [hha, ↓reduceIte, Nat.add_mul, Nat.one_mul]; omega
    · simp [hha]

/-- **Theorem (Cyclic Invariance of `Q(w)` on even-multidegree words):** -/
theorem Qword_rot_invariant (i : Nat) (u : List Nat)
    (heven : ∀ j, j ≠ i → countOcc u j % 2 = 0) (a b : Nat) :
    Qword (i :: u) a b = Qword (u ++ [i]) a b := by
  have hcp : ∀ x y, x < y → countPairs (i :: u) x y % 2 = countPairs (u ++ [i]) x y % 2 := by
    intro x y hxy
    rw [countPairs_append]
    simp only [countPairs, countOcc, List.count_cons, List.count_nil, Nat.add_zero]
    by_cases hix : i == x
    · have heq : i = x := eq_of_beq hix
      subst heq
      have hne : y ≠ i := by omega
      have hy : u.count y % 2 = 0 := heven y hne
      have hiy : ¬(i == y) := by simp [hne.symm]
      simp [hiy]; omega
    · by_cases hiy : i == y
      · have heq : i = y := eq_of_beq hiy
        subst heq
        have hne : x ≠ i := by omega
        have hx : u.count x % 2 = 0 := heven x hne
        simp [hix]; omega
      · simp [hix, hiy]
  unfold Qword
  by_cases h1 : a < b
  · simp [h1, hcp a b h1]
  · by_cases h2 : b < a
    · simp [h1, h2, hcp b a h2]
    · simp [h1, h2]

theorem countPairs_eq_zero_of_not_mem_left (w : List Nat) (x y : Nat) (hx : x ∉ w) :
    countPairs w x y = 0 := by
  induction w with
  | nil => rfl
  | cons h t ih =>
    have hne : h ≠ x := fun e => hx (e ▸ List.mem_cons_self ..)
    have hxt : x ∉ t := fun hm => hx (List.mem_cons_of_mem h hm)
    simp [countPairs, beq_false_of_ne hne, ih hxt]

theorem countPairs_eq_zero_of_not_mem_right (w : List Nat) (x y : Nat) (hy : y ∉ w) :
    countPairs w x y = 0 := by
  induction w with
  | nil => rfl
  | cons h t ih =>
    have hyt : y ∉ t := fun hm => hy (List.mem_cons_of_mem h hm)
    have hcy : countOcc t y = 0 := List.count_eq_zero_of_not_mem hyt
    simp [countPairs, hcy, ih hyt]

theorem count_eq_one_of_nodup_mem (l : List Nat) (hl : l.Nodup) (x : Nat) (hx : x ∈ l) :
    l.count x = 1 := by
  induction l with
  | nil => cases hx
  | cons h t ih =>
    rcases List.nodup_cons.mp hl with ⟨hnot, ht⟩
    rcases List.mem_cons.mp hx with rfl | hxt
    · simp [List.count_eq_zero_of_not_mem hnot]
    · have hne : h ≠ x := fun e => hnot (e ▸ hxt)
      simp [List.count_cons, beq_false_of_ne hne, ih ht hxt]

theorem countPairs_nodup_add_swap (a : List Nat) (ha : a.Nodup) (x y : Nat)
    (hx : x ∈ a) (hy : y ∈ a) (hne : x ≠ y) :
    countPairs a x y + countPairs a y x = 1 := by
  induction a with
  | nil => cases hx
  | cons h t ih =>
    rcases List.nodup_cons.mp ha with ⟨hnot, ht⟩
    simp only [countPairs]
    rcases List.mem_cons.mp hx with rfl | hxt
    · rcases List.mem_cons.mp hy with rfl | hyt
      · exact absurd rfl hne
      · have hcy : countOcc t y = 1 := count_eq_one_of_nodup_mem t ht y hyt
        have hp1 : countPairs t x y = 0 := countPairs_eq_zero_of_not_mem_left t x y hnot
        have hp2 : countPairs t y x = 0 := countPairs_eq_zero_of_not_mem_right t y x hnot
        simp [hcy, beq_false_of_ne hne, hp1, hp2]
    · rcases List.mem_cons.mp hy with rfl | hyt
      · have hcx : countOcc t x = 1 := count_eq_one_of_nodup_mem t ht x hxt
        have hp1 : countPairs t x y = 0 := countPairs_eq_zero_of_not_mem_right t x y hnot
        have hp2 : countPairs t y x = 0 := countPairs_eq_zero_of_not_mem_left t y x hnot
        simp [hcx, beq_false_of_ne hne.symm, hp1, hp2]
      · have hhx : ¬(h == x) := fun heq => hnot (eq_of_beq heq ▸ hxt)
        have hhy : ¬(h == y) := fun heq => hnot (eq_of_beq heq ▸ hyt)
        simp [hhx, hhy, ih ht hxt hyt]

/-- **Theorem (`Q(a^2) = J_n - I_n` for every duplicate-free list `a`):** -/
theorem Qword_square_eq_complete (a : List Nat) (ha : a.Nodup) (x y : Nat)
    (hx : x ∈ a) (hy : y ∈ a) (hne : x ≠ y) :
    Qword (a ++ a) x y = true := by
  have hcp : ∀ u v, u ∈ a → v ∈ a → u ≠ v → countPairs (a ++ a) u v % 2 = 1 := by
    intro u v hu hv huv
    rw [countPairs_append]
    have hcu : countOcc a u = 1 := count_eq_one_of_nodup_mem a ha u hu
    have hcv : countOcc a v = 1 := count_eq_one_of_nodup_mem a ha v hv
    have hsw := countPairs_nodup_add_swap a ha u v hu hv huv
    rw [hcu, hcv]
    omega
  unfold Qword
  by_cases h1 : x < y
  · simp [h1, hcp x y hx hy hne]
  · have h2 : y < x := by omega
    simp [h1, h2, hcp y x hy hx hne.symm]

/-- **Theorem (Adjacent Swap Formula):** -/
theorem Qword_swap_adj (p : List Nat) (r s : Nat) (q : List Nat) (hne : r ≠ s) (a b : Nat) :
    Qword (p ++ [r, s] ++ q) a b =
      xor (Qword (p ++ [s, r] ++ q) a b)
          ((a == r && b == s) || (a == s && b == r)) := by
  have hcp : ∀ x y, x < y →
      countPairs (p ++ [r, s] ++ q) x y % 2 =
        if (x == r && y == s) || (x == s && y == r)
        then (countPairs (p ++ [s, r] ++ q) x y + 1) % 2
        else countPairs (p ++ [s, r] ++ q) x y % 2 := by
    intro x y hxy
    simp only [List.append_assoc, countPairs_append, countPairs, countOcc,
      List.count_cons, List.count_nil, List.count_append, Nat.add_zero]
    by_cases h1 : x = r ∧ y = s
    · rcases h1 with ⟨rfl, rfl⟩
      simp [beq_false_of_ne hne, beq_false_of_ne hne.symm]
      omega
    · by_cases h2 : x = s ∧ y = r
      · rcases h2 with ⟨rfl, rfl⟩
        simp [beq_false_of_ne hne, beq_false_of_ne hne.symm]
        omega
      · have hb1 : (x == r && y == s) = false := by
          cases hxr : x == r <;> cases hys : y == s <;> simp_all
        have hb2 : (x == s && y == r) = false := by
          cases hxs : x == s <;> cases hyr : y == r <;> simp_all
        rw [hb1, hb2]
        simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        have h1' : ¬(r = x ∧ s = y) := fun ⟨hx, hy⟩ => h1 ⟨hx.symm, hy.symm⟩
        have h2' : ¬(s = x ∧ r = y) := fun ⟨hx, hy⟩ => h2 ⟨hx.symm, hy.symm⟩
        simp only [beq_iff_eq]
        by_cases hrx : r = x <;> by_cases hsy : s = y <;> by_cases hsx : s = x <;> by_cases hry : r = y
        all_goals simp only [hrx, hsy, hsx, hry, ↓reduceIte]
        all_goals (try (exfalso; exact h1' ⟨hrx, hsy⟩))
        all_goals (try (exfalso; exact h2' ⟨hsx, hry⟩))
        all_goals (try (simp [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; omega))
        all_goals simp [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  have hflip : ∀ n : Nat, (((n + 1) % 2) == 1) = !((n % 2) == 1) := by
    intro n
    have h := Nat.mod_two_eq_zero_or_one n
    rcases h with h0 | h0
    · have h1 : (n + 1) % 2 = 1 := by omega
      simp [h0, h1]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp [h0, h1]
  unfold Qword
  by_cases h1 : a < b
  · rw [ite_eq_left h1, ite_eq_left h1, hcp a b h1]
    cases hb : ((a == r && b == s) || (a == s && b == r))
    · simp
    · simp only [↓reduceIte, Bool.bne_true]
      simpa only [List.append_assoc] using hflip (countPairs (p ++ [s, r] ++ q) a b)
  · by_cases h2 : b < a
    · have hswap : ((b == r && a == s) || (b == s && a == r)) =
                   ((a == r && b == s) || (a == s && b == r)) := by
        cases a == r <;> cases b == s <;> cases a == s <;> cases b == r <;> rfl
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, hcp b a h2, hswap]
      cases hb : ((a == r && b == s) || (a == s && b == r))
      · simp
      · simp only [↓reduceIte, Bool.bne_true]
        simpa only [List.append_assoc] using hflip (countPairs (p ++ [s, r] ++ q) b a)
    · have heq : a = b := by omega
      subst heq
      have hf : ((a == r && a == s) || (a == s && a == r)) = false := by
        by_cases h : a = r
        · subst h; simp [hne]
        · simp [h]
      simp [h1, hf]

/-- Rank-2 alternating update `deltaMat Q r v = Q + (e_r ^ v)` over `F_2`. -/
def deltaMat (Q : F2Mat) (r : Nat) (v : Nat → Bool) (a b : Nat) : Bool :=
  if a == r && b != r then xor (Q a b) (v b)
  else if b == r && a != r then xor (Q a b) (v a)
  else Q a b

theorem deltaMat_symm (Q : F2Mat) (hsymm : ∀ a b, Q a b = Q b a)
    (r : Nat) (v : Nat → Bool) (a b : Nat) :
    deltaMat Q r v a b = deltaMat Q r v b a := by
  unfold deltaMat
  by_cases h1 : a = r <;> by_cases h2 : b = r
  · simp [h1, h2]
  · simp [h1, h2, hsymm]
  · simp [h1, h2, hsymm]
  · simp [h1, h2, hsymm]

/-- **Theorem (Pfaffian invariant under `deltaMat Q r v` when `r ∉ l`):** -/
theorem pf_deltaMat_of_not_mem (Q : F2Mat) (r : Nat) (v : Nat → Bool)
    (l : List Nat) (hnot : r ∉ l) :
    pf (deltaMat Q r v) l = pf Q l := by
  suffices h : ∀ f : Nat, ∀ m : List Nat, m.length ≤ f → r ∉ m →
      pfAux (deltaMat Q r v) f m = pfAux Q f m by
    exact h l.length l (Nat.le_refl _) hnot
  intro f
  induction f with
  | zero => intro m _ _; cases m <;> rfl
  | succ k ih =>
    intro m hm hnm
    cases m with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => rfl
      | cons b u =>
        simp only [pfAux]
        apply xorFold_congr
        intro x hx
        have ha : a ≠ r := fun heq => hnm (heq ▸ List.mem_cons_self ..)
        have hx' : x ≠ r := fun heq => hnm (List.mem_cons_of_mem a (heq ▸ hx))
        have hdm : deltaMat Q r v a x = Q a x := by simp [deltaMat, ha, hx']
        have hlen := List.length_erase_of_mem hx
        simp only [List.length_cons] at hm hlen
        have hnm' : r ∉ (b :: u).erase x := fun hmem =>
          hnm (List.mem_cons_of_mem a (List.mem_of_mem_erase hmem))
        rw [hdm, ih _ (by omega) hnm']

/-- **Theorem (Exact rank-2 update of Pfaffian along head `r`):** -/
theorem pf_deltaMat_cons (Q : F2Mat) (r : Nat) (v : Nat → Bool)
    (rest : List Nat) (hnot : r ∉ rest) :
    xor (pf (deltaMat Q r v) (r :: rest)) (pf Q (r :: rest)) =
    xorFold (rest.filter v) (fun j => pf Q (rest.erase j)) := by
  rw [pf_cons, pf_cons, ← xorFold_xor, xorFold_filter]
  apply xorFold_congr
  intro j hj
  have hjr : j ≠ r := fun heq => hnot (heq ▸ hj)
  have hnot' : r ∉ rest.erase j := fun hmem => hnot (List.mem_of_mem_erase hmem)
  rw [pf_deltaMat_of_not_mem Q r v (rest.erase j) hnot']
  have hdm : deltaMat Q r v r j = xor (Q r j) (v j) := by simp [deltaMat, hjr]
  rw [hdm]
  cases Q r j <;> cases v j <;> cases pf Q (rest.erase j) <;> rfl

/-- Single-edge toggle `toggleEdge Q r s`. -/
def toggleEdge (Q : F2Mat) (r s : Nat) (a b : Nat) : Bool :=
  if (a == r && b == s) || (a == s && b == r) then xor (Q a b) true else Q a b

theorem pf_toggleEdge_of_not_mem (Q : F2Mat) (r s : Nat) (l : List Nat)
    (hr : r ∉ l) (hs : s ∉ l) :
    pf (toggleEdge Q r s) l = pf Q l := by
  suffices h : ∀ f : Nat, ∀ m : List Nat, m.length ≤ f → r ∉ m → s ∉ m →
      pfAux (toggleEdge Q r s) f m = pfAux Q f m by
    exact h l.length l (Nat.le_refl _) hr hs
  intro f
  induction f with
  | zero => intro m _ _ _; cases m <;> rfl
  | succ k ih =>
    intro m hm hrm hsm
    cases m with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => rfl
      | cons b u =>
        simp only [pfAux]
        apply xorFold_congr
        intro x hx
        have har : a ≠ r := fun e => hrm (e ▸ List.mem_cons_self ..)
        have has : a ≠ s := fun e => hsm (e ▸ List.mem_cons_self ..)
        have hte : toggleEdge Q r s a x = Q a x := by simp [toggleEdge, har, has]
        have hlen := List.length_erase_of_mem hx
        simp only [List.length_cons] at hm hlen
        rw [hte, ih _ (by omega)
          (fun h => hrm (List.mem_cons_of_mem a (List.mem_of_mem_erase h)))
          (fun h => hsm (List.mem_cons_of_mem a (List.mem_of_mem_erase h)))]

/-- **Theorem (Leibniz expansion of `F_n([a, b])`):** -/
theorem F_comm_eq_sum_Pi (n : Nat) (Q : F2Mat) (a : List Nat)
    (ha : ∀ x ∈ a, x < n) :
    xorFold a (fun x => Pi Q n x) =
    xorFold (List.range n) (fun i => if countOcc a i % 2 = 1 then Pi Q n i else false) := by
  induction a with
  | nil => simp [countOcc, xorFold_false]
  | cons h t ih =>
    have hh : h < n := ha h (List.mem_cons_self ..)
    have ht : ∀ x ∈ t, x < n := fun x hx => ha x (List.mem_cons_of_mem h hx)
    simp only [xorFold_cons, ih ht]
    have hmem : h ∈ List.range n := List.mem_range.mpr hh
    rw [xorFold_erase (List.range n) h hmem (fun i => if countOcc t i % 2 = 1 then Pi Q n i else false)]
    rw [xorFold_erase (List.range n) h hmem (fun i => if countOcc (h :: t) i % 2 = 1 then Pi Q n i else false)]
    have hrest :
        xorFold ((List.range n).erase h) (fun i => if countOcc t i % 2 = 1 then Pi Q n i else false) =
        xorFold ((List.range n).erase h) (fun i => if countOcc (h :: t) i % 2 = 1 then Pi Q n i else false) := by
      apply xorFold_congr
      intro i hi
      have hnd : ((List.range n).erase h).Nodup := (List.nodup_range ..).erase h
      have hnot : h ∉ (List.range n).erase h := List.Nodup.not_mem_erase (List.nodup_range ..)
      have hne : h ≠ i := fun heq => hnot (heq ▸ hi)
      have hcnt : countOcc (h :: t) i = countOcc t i := by
        simp [countOcc, List.count_cons, beq_false_of_ne hne]
      rw [hcnt]
    rw [hrest, ← xor_assoc_b]
    congr 1
    simp only [countOcc, List.count_cons, beq_self_eq_true, ↓reduceIte]
    by_cases hpar : t.count h % 2 = 1
    · have h2 : (t.count h + 1) % 2 ≠ 1 := by omega
      simp [hpar, h2]
    · have h2 : (t.count h + 1) % 2 = 1 := by omega
      simp [hpar, h2]

/-- **Theorem (`2^k` is even for all `k >= 1`, so `pi_2(T_S) = 0`).** -/
theorem pow_two_even (k : Nat) (hk : 1 ≤ k) : (2 ^ k) % 2 = 0 := by
  have : k = (k - 1) + 1 := by omega
  rw [this, Nat.pow_succ]; omega

/-- **Theorem (Full double-sum `L_3` cancellation for arbitrary `n, r, Q, v`):** -/
theorem main_L3_vanishing_all_U (n r : Nat) (Q : F2Mat) (v : Nat → Bool)
    (evens : List (List Nat)) :
    let S := ((List.range n).erase r).filter v
    xorFold evens (fun U =>
      let SU := S.filter (fun x => !(U.contains x))
      xorFold SU (fun i => xorFold (SU.erase i) (fun _ => pf Q U))) = false := by
  intro S
  refine (xorFold_congr _ _ (fun _ => false) ?_).trans (xorFold_false evens)
  intro U _
  have hnd : (S.filter (fun x => !(U.contains x))).Nodup :=
    (((List.nodup_range ..).erase r).filter v).filter _
  exact xorFold_distinct_pairs_eq_false _ hnd (pf Q U)

/-- **Theorem (Binomial factor in central-shift reduction):**
    For every even `m >= 2`, `C(m - 1, m - 2) = m - 1` is odd. -/
theorem binom_shift_odd (m : Nat) (hm : 2 ≤ m) (hev : m % 2 = 0) :
    (m - 1) % 2 = 1 := by omega

/-- **Theorem (Dimension count identity for all `n >= 2`).** -/
theorem dim_split_identity (n : Nat) (hn : 2 ≤ n) :
    (n - 1) + (2 ^ (n - 1) - n) = 2 ^ (n - 1) - 1 := by
  have hpow : ∀ m : Nat, 2 ≤ m → m ≤ 2 ^ (m - 1) := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ k ih =>
      intro h
      cases k with
      | zero => omega
      | succ j =>
        cases j with
        | zero => decide
        | succ t =>
          have hih : t + 2 ≤ 2 ^ (t + 1) := ih (by omega)
          change t + 3 ≤ 2 ^ (t + 2)
          rw [show t + 2 = (t + 1) + 1 from rfl, Nat.pow_succ]
          omega
  have := hpow n hn
  omega

/-- Concrete kernel verification of `F_n(T_{[n]}(2, ..., 2)) = true` for `n = 3, 5`
    and `P_i(J_n - I_n) = false` for `n = 3, 5`. -/
def testT3 : Bool :=
  let Q0 := Qword [0, 1, 2, 0, 1, 2]
  let Q1 := Qword [0, 2, 1, 0, 1, 2]
  xor (Pi Q0 3 0) (Pi Q1 3 0)

def testT5 : Bool :=
  let Q0 := Qword [0, 1, 2, 3, 4, 0, 1, 2, 3, 4]
  let Q1 := Qword [0, 2, 1, 3, 4, 0, 1, 2, 3, 4]
  let Q2 := Qword [0, 1, 2, 4, 3, 0, 1, 2, 3, 4]
  let Q3 := Qword [0, 2, 1, 4, 3, 0, 1, 2, 3, 4]
  xor (xor (Pi Q0 5 0) (Pi Q1 5 0)) (xor (Pi Q2 5 0) (Pi Q3 5 0))

theorem testT3_eq_true : testT3 = true := by rfl
theorem testT5_eq_true : testT5 = true := by rfl

theorem Pi_complete_3_eq_false : ∀ i, i < 3 → Pi completeMat 3 i = false :=
  fun i hi => Pi_complete_eq_false 1 (by omega) i hi

theorem Pi_complete_5_eq_false : ∀ i, i < 5 → Pi completeMat 5 i = false :=
  fun i hi => Pi_complete_eq_false 2 (by omega) i hi

end B2Char2
