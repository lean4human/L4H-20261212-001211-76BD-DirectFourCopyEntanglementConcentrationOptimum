import Mathlib

open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace FourCopy.FiniteInstrument

abbrev Q := (Fin 2 × Fin 2) × (Fin 2 × Fin 2)
abbrev History := List ℕ
abbrev Effect := Matrix Q Q ℂ
abbrev Kraus := Matrix (Fin 2) Q ℂ

def child (h : History) (outcome : ℕ) : History := h ++ [outcome]
def terminal (kind : History → Fin 4) (h : History) : Prop := kind h = 2 ∨ kind h = 3

def IsInstrument (kind : History → Fin 4) (A B : History → Effect) (K L : History → Kraus) : Prop :=
  A [] = 1 ∧ B [] = 1 ∧
  (∀ h, (A h).PosSemidef ∧ (B h).PosSemidef) ∧
  (∀ h, kind h = 0 →
    (∀ outcome, B (child h outcome) = B h) ∧
    (∀ i j : Q, HasSum (fun outcome => A (child h outcome) i j) (A h i j))) ∧
  (∀ h, kind h = 1 →
    (∀ outcome, A (child h outcome) = A h) ∧
    (∀ i j : Q, HasSum (fun outcome => B (child h outcome) i j) (B h i j))) ∧
  (∀ h, terminal kind h → ∀ outcome, A (child h outcome) = 0 ∧ B (child h outcome) = 0) ∧
  (∀ h, kind h = 2 → A h = (K h)ᴴ * K h ∧ B h = (L h)ᴴ * L h) ∧
  (∀ row column : Q × Q,
    HasSum (fun h : History =>
      if kind h = 2 ∨ kind h = 3 then A h row.1 column.1 * B h row.2 column.2 else 0)
      (if row = column then 1 else 0))

structure Node where
  kind : Fin 4
  A : Effect
  B : Effect
  K : Kraus := 0
  L : Kraus := 0

def failure (A B : Effect) : Node := ⟨3,A,B,0,0⟩
def success (K L : Kraus) : Node := ⟨2,Kᴴ*K,Lᴴ*L,K,L⟩

inductive Tree where
  | leaf (node : Node)
  | alice (A B : Effect) (branches : List Tree)
  | bob (A B : Effect) (branches : List Tree)

def Tree.node : Tree → Node
  | .leaf n => n
  | .alice A B _ => ⟨0,A,B,0,0⟩
  | .bob A B _ => ⟨1,A,B,0,0⟩

def Tree.next : Tree → ℕ → Tree
  | .leaf _, _ => .leaf (failure 0 0)
  | .alice _ B bs, i => bs[i]?.getD (.leaf (failure 0 B))
  | .bob A _ bs, i => bs[i]?.getD (.leaf (failure A 0))

def Tree.walk (T : Tree) : History → Tree
  | [] => T
  | i::rest => (T.next i).walk rest

theorem Tree.walk_append (T : Tree) (h g : History) :
    T.walk (h ++ g) = (T.walk h).walk g := by
  induction h generalizing T with
  | nil => rfl
  | cons i h ih => exact ih (T.next i)

def Node.Valid (n : Node) : Prop :=
  n.A.PosSemidef ∧ n.B.PosSemidef ∧ (n.kind = 2 → n.A = n.Kᴴ*n.K ∧ n.B = n.Lᴴ*n.L)

def Node.IsTerminal (n : Node) : Prop := n.kind = 2 ∨ n.kind = 3

inductive Tree.Valid : Tree → Prop
  | leaf {n : Node} : n.Valid → n.IsTerminal → Valid (.leaf n)
  | alice {A B : Effect} {bs : List Tree} :
      A.PosSemidef → B.PosSemidef →
      (∀ i : Fin bs.length, Valid bs[i]) →
      (∀ i : Fin bs.length, bs[i].node.B = B) →
      (∑ i : Fin bs.length, bs[i].node.A) = A →
      Valid (.alice A B bs)
  | bob {A B : Effect} {bs : List Tree} :
      A.PosSemidef → B.PosSemidef →
      (∀ i : Fin bs.length, Valid bs[i]) →
      (∀ i : Fin bs.length, bs[i].node.A = A) →
      (∑ i : Fin bs.length, bs[i].node.B) = B →
      Valid (.bob A B bs)

private theorem failure_valid {A B : Effect} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    Tree.Valid (.leaf (failure A B)) :=
  .leaf ⟨hA,hB,by simp [failure]⟩ (Or.inr rfl)

private theorem success_valid (K L : Kraus) : Tree.Valid (.leaf (success K L)) :=
  .leaf ⟨Matrix.posSemidef_conjTranspose_mul_self _,
    Matrix.posSemidef_conjTranspose_mul_self _, fun _ => ⟨rfl,rfl⟩⟩ (Or.inl rfl)

theorem Tree.Valid.node {T : Tree} (h : T.Valid) : T.node.Valid := by
  cases h with
  | leaf hn _ => exact hn
  | alice ha hb _ _ _ => exact ⟨ha,hb,by simp [Tree.node]⟩
  | bob ha hb _ _ _ => exact ⟨ha,hb,by simp [Tree.node]⟩

private theorem next_alice_of_lt (A B : Effect) (bs : List Tree) {i : ℕ} (hi : i < bs.length) :
    (Tree.alice A B bs).next i = bs[i] := by simp [Tree.next, List.getElem?_eq_getElem hi]

private theorem next_bob_of_lt (A B : Effect) (bs : List Tree) {i : ℕ} (hi : i < bs.length) :
    (Tree.bob A B bs).next i = bs[i] := by simp [Tree.next, List.getElem?_eq_getElem hi]

private theorem next_alice_of_le (A B : Effect) (bs : List Tree) {i : ℕ} (hi : bs.length ≤ i) :
    (Tree.alice A B bs).next i = .leaf (failure 0 B) := by
  simp [Tree.next, List.getElem?_eq_none hi]

private theorem next_bob_of_le (A B : Effect) (bs : List Tree) {i : ℕ} (hi : bs.length ≤ i) :
    (Tree.bob A B bs).next i = .leaf (failure A 0) := by
  simp [Tree.next, List.getElem?_eq_none hi]

theorem Tree.Valid.next {T : Tree} (h : T.Valid) (i : ℕ) : (T.next i).Valid := by
  cases h with
  | leaf => exact failure_valid .zero .zero
  | @alice A B bs hA hB hbs hfixed hsum =>
    by_cases hi : i < bs.length
    · rw [next_alice_of_lt _ _ _ hi]
      exact hbs ⟨i,hi⟩
    · rw [next_alice_of_le _ _ _ (Nat.le_of_not_gt hi)]
      exact failure_valid .zero hB
  | @bob A B bs hA hB hbs hfixed hsum =>
    by_cases hi : i < bs.length
    · rw [next_bob_of_lt _ _ _ hi]
      exact hbs ⟨i,hi⟩
    · rw [next_bob_of_le _ _ _ (Nat.le_of_not_gt hi)]
      exact failure_valid hA .zero

theorem Tree.Valid.walk {T : Tree} (ht : T.Valid) (h : History) : (T.walk h).Valid := by
  induction h generalizing T with
  | nil => exact ht
  | cons i h ih => exact ih (ht.next i)

private theorem hasSum_nat_of_fin {R : Type*} [AddCommMonoid R] [TopologicalSpace R]
    (f : ℕ → R) (n : ℕ) (hf : ∀ i, n ≤ i → f i = 0) :
    HasSum f (∑ i : Fin n, f i.val) := by
  rw [Fin.sum_univ_eq_sum_range]
  exact hasSum_sum_of_ne_finset_zero (fun i hi => hf i (by simpa using hi))

theorem Tree.Valid.alice_spec {T : Tree} (h : T.Valid) (hk : T.node.kind = 0) :
    (∀ i, (T.next i).node.B = T.node.B) ∧
    (∀ row col : Q, HasSum (fun i => (T.next i).node.A row col) (T.node.A row col)) := by
  cases h with
  | leaf _ ht => rcases ht with ht|ht <;> rw [Tree.node, ht] at hk <;> contradiction
  | @alice A B bs hA hB hbs hfixed hsum =>
    constructor
    · intro i
      by_cases hi : i < bs.length
      · rw [next_alice_of_lt _ _ _ hi]
        exact hfixed ⟨i,hi⟩
      · rw [next_alice_of_le _ _ _ (Nat.le_of_not_gt hi)]
        rfl
    · intro row col
      have hs := hasSum_nat_of_fin (fun i => ((Tree.alice A B bs).next i).node.A row col)
        bs.length (fun i hi => by rw [next_alice_of_le _ _ _ hi]; rfl)
      convert hs using 1
      rw [← hsum]
      simp only [Tree.node, Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [next_alice_of_lt _ _ _ i.isLt]
      rfl
  | bob => simp [Tree.node] at hk

theorem Tree.Valid.bob_spec {T : Tree} (h : T.Valid) (hk : T.node.kind = 1) :
    (∀ i, (T.next i).node.A = T.node.A) ∧
    (∀ row col : Q, HasSum (fun i => (T.next i).node.B row col) (T.node.B row col)) := by
  cases h with
  | leaf _ ht => rcases ht with ht|ht <;> rw [Tree.node, ht] at hk <;> contradiction
  | alice => simp [Tree.node] at hk
  | @bob A B bs hA hB hbs hfixed hsum =>
    constructor
    · intro i
      by_cases hi : i < bs.length
      · rw [next_bob_of_lt _ _ _ hi]
        exact hfixed ⟨i,hi⟩
      · rw [next_bob_of_le _ _ _ (Nat.le_of_not_gt hi)]
        rfl
    · intro row col
      have hs := hasSum_nat_of_fin (fun i => ((Tree.bob A B bs).next i).node.B row col)
        bs.length (fun i hi => by rw [next_bob_of_le _ _ _ hi]; rfl)
      convert hs using 1
      rw [← hsum]
      simp only [Tree.node, Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [next_bob_of_lt _ _ _ i.isLt]
      rfl

theorem Tree.terminal_spec (T : Tree) (hk : T.node.IsTerminal) (i : ℕ) :
    (T.next i).node.A = 0 ∧ (T.next i).node.B = 0 := by
  cases T with
  | leaf => exact ⟨rfl,rfl⟩
  | alice => simp [Node.IsTerminal, Tree.node] at hk
  | bob => simp [Node.IsTerminal, Tree.node] at hk


def Tree.leafPair (T : Tree) (row col : Q × Q) (h : History) : ℂ :=
  let n := (T.walk h).node
  if n.kind = 2 ∨ n.kind = 3 then n.A row.1 col.1 * n.B row.2 col.2 else 0

private theorem failure_zero_pair_left (B : Effect) (row col : Q × Q) (h : History) :
    (Tree.leaf (failure 0 B)).leafPair row col h = 0 := by
  cases h with
  | nil => simp [Tree.leafPair, Tree.walk, Tree.node, failure]
  | cons i h =>
    change (Tree.leaf (failure 0 0)).leafPair row col h = 0
    exact failure_zero_pair_left 0 row col h
termination_by h.length

private theorem failure_zero_pair_right (A : Effect) (row col : Q × Q) (h : History) :
    (Tree.leaf (failure A 0)).leafPair row col h = 0 := by
  cases h with
  | nil => simp [Tree.leafPair, Tree.walk, Tree.node, failure]
  | cons i h =>
    change (Tree.leaf (failure 0 0)).leafPair row col h = 0
    exact failure_zero_pair_left 0 row col h

private def onBranch (i : ℕ) (f : History → ℂ) (h : History) : ℂ :=
  match h with
  | [] => 0
  | j::rest => if j = i then f rest else 0

private theorem hasSum_onBranch (i : ℕ) {f : History → ℂ} {z : ℂ} (hf : HasSum f z) :
    HasSum (onBranch i f) z := by
  have hinj : Function.Injective (List.cons i : History → History) :=
    fun _ _ h => (List.cons.inj h).2
  apply (hinj.hasSum_iff (f := onBranch i f) ?_).mp
  · simpa [Function.comp_def, onBranch] using hf
  · rintro (_ | ⟨j, h⟩) hh
    · rfl
    · have hne : j ≠ i := fun hj => hh ⟨h, by rw [hj]⟩
      simp [onBranch, hne]

private theorem hasSum_branches (T : Tree) (row col : Q × Q) (n : ℕ)
    (z : Fin n → ℂ) (hnil : T.leafPair row col [] = 0)
    (hzero : ∀ i ≥ n, ∀ h, (T.next i).leafPair row col h = 0)
    (hs : ∀ i : Fin n, HasSum ((T.next i).leafPair row col) (z i)) :
    HasSum (T.leafPair row col) (∑ i, z i) := by
  have hsum := hasSum_sum (s := (Finset.univ : Finset (Fin n)))
    (fun i _ => hasSum_onBranch i.val (hs i))
  have heq : (fun h => ∑ i : Fin n, onBranch i.val ((T.next i).leafPair row col) h) =
      T.leafPair row col := by
    funext h
    cases h with
    | nil => simpa [onBranch] using hnil.symm
    | cons j h =>
      change (∑ i : Fin n, if j = i.val then (T.next i.val).leafPair row col h else 0) =
        (T.next j).leafPair row col h
      by_cases hj : j < n
      · let j' : Fin n := ⟨j,hj⟩
        rw [Finset.sum_eq_single j']
        · simp [j']
        · intro i _ hi
          have hne : j ≠ i.val := fun he => hi (Fin.ext he.symm)
          simp [hne]
        · simp
      · rw [hzero j (Nat.le_of_not_gt hj)]
        apply Finset.sum_eq_zero
        intro i _
        have hne : j ≠ i.val := fun he => hj (he ▸ i.isLt)
        simp [hne]
  exact heq ▸ hsum

theorem Tree.Valid.leafPair_hasSum {T : Tree} (ht : T.Valid) (row col : Q × Q) :
    HasSum (T.leafPair row col) (T.node.A row.1 col.1 * T.node.B row.2 col.2) := by
  induction ht with
  | @leaf nd hv hend =>
    have he (h : History) (hn : h ≠ []) : (Tree.leaf nd).leafPair row col h = 0 := by
      cases h with
      | nil => contradiction
      | cons i rest => exact failure_zero_pair_left 0 row col rest
    have hs := hasSum_single ([] : History) he
    change HasSum ((Tree.leaf nd).leafPair row col)
      (if nd.kind = 2 ∨ nd.kind = 3 then nd.A row.1 col.1 * nd.B row.2 col.2 else 0) at hs
    change nd.kind = 2 ∨ nd.kind = 3 at hend
    rwa [ite_eq_left hend] at hs
  | @alice A B bs hA hB hbs hfixed hsum ih =>
    let vals (i : Fin bs.length) := bs[i].node.A row.1 col.1 * B row.2 col.2
    have hs := hasSum_branches (Tree.alice A B bs) row col bs.length vals
      (by simp [Tree.leafPair, Tree.walk, Tree.node])
      (fun i hi r => by rw [next_alice_of_le _ _ _ hi]; exact failure_zero_pair_left _ _ _ _)
      (fun i => by
        have hi : (Tree.alice A B bs).next i.val = bs[i] := next_alice_of_lt _ _ _ i.isLt
        rw [hi]
        simpa only [vals, hfixed i] using ih i)
    have he : (∑ i, vals i) = A row.1 col.1 * B row.2 col.2 := by
      rw [← hsum]
      simp only [vals, Matrix.sum_apply, Finset.sum_mul]
    rw [he] at hs
    exact hs
  | @bob A B bs hA hB hbs hfixed hsum ih =>
    let vals (i : Fin bs.length) := A row.1 col.1 * bs[i].node.B row.2 col.2
    have hs := hasSum_branches (Tree.bob A B bs) row col bs.length vals
      (by simp [Tree.leafPair, Tree.walk, Tree.node])
      (fun i hi r => by rw [next_bob_of_le _ _ _ hi]; exact failure_zero_pair_right _ _ _ _)
      (fun i => by
        have hi : (Tree.bob A B bs).next i.val = bs[i] := next_bob_of_lt _ _ _ i.isLt
        rw [hi]
        simpa only [vals, hfixed i] using ih i)
    have he : (∑ i, vals i) = A row.1 col.1 * B row.2 col.2 := by
      rw [← hsum]
      simp only [vals, Matrix.sum_apply, Finset.mul_sum]
    rw [he] at hs
    exact hs

theorem Tree.instrument {T : Tree} (hT : T.Valid) (hA : T.node.A = 1) (hB : T.node.B = 1) :
    IsInstrument (fun h => (T.walk h).node.kind) (fun h => (T.walk h).node.A)
      (fun h => (T.walk h).node.B) (fun h => (T.walk h).node.K) (fun h => (T.walk h).node.L) := by
  refine ⟨hA,hB,?_,?_,?_,?_,?_,?_⟩
  · intro h
    exact ⟨(hT.walk h).node.1,(hT.walk h).node.2.1⟩
  · intro h hk
    simpa only [child, Tree.walk_append, Tree.walk] using (hT.walk h).alice_spec hk
  · intro h hk
    simpa only [child, Tree.walk_append, Tree.walk] using (hT.walk h).bob_spec hk
  · intro h hk i
    simpa only [child, Tree.walk_append, Tree.walk] using (T.walk h).terminal_spec hk i
  · intro h hk
    exact (hT.walk h).node.2.2 hk
  · intro row col
    change HasSum (T.leafPair row col) _
    have hs := hT.leafPair_hasSum row col
    rw [hA,hB] at hs
    by_cases h1 : row.1 = col.1 <;> by_cases h2 : row.2 = col.2 <;>
      simpa [Matrix.one_apply, Prod.ext_iff, h1,h2] using hs

end FourCopy.FiniteInstrument
