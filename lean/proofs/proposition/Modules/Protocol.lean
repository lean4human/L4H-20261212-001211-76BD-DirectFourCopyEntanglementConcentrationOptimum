import Tree

open scoped BigOperators Matrix ComplexOrder
open Matrix
namespace FourCopy.FiniteInstrument

structure Data where
  P0 : Effect
  P1 : Effect
  P2 : Effect
  BOne : Fin 3 → Effect
  KOne : Fin 3 → Fin 3 → Kraus
  LOne : Fin 3 → Fin 3 → Kraus
  KTwo : Kraus
  LTwo : Kraus

def gram (K : Kraus) : Effect := Kᴴ*K

private def layer (i : Fin 9) : Fin 3 := ⟨i.val / 3, by omega⟩
private def pair (i : Fin 9) : Fin 3 := ⟨i.val % 3, by omega⟩

structure Data.Valid (D : Data) : Prop where
  pos0 : D.P0.PosSemidef
  pos1 : D.P1.PosSemidef
  pos2 : D.P2.PosSemidef
  sumRoot : D.P0 + D.P1 + D.P2 = 1
  posBOne : ∀ r, (D.BOne r).PosSemidef
  sumBOne : (∑ r, D.BOne r) = D.P1
  complement1 : (1 - D.P1).PosSemidef
  complement2 : (1 - D.P2).PosSemidef
  sumKOne : (∑ l : Fin 3, ∑ p : Fin 3, gram (D.KOne l p)) = D.P1
  LOneRemainder : ∀ r p, (D.BOne r - gram (D.LOne r p)).PosSemidef
  KTwoComplete : gram D.KTwo = D.P2
  LTwoRemainder : (D.P2 - gram D.LTwo).PosSemidef

private def finalStep (B : Effect) (K L : Kraus) : Tree :=
  .bob (gram K) B [.leaf (success K L), .leaf (failure (gram K) (B-gram L))]

private def measureOne (D : Data) (r : Fin 3) : Tree :=
  .alice D.P1 (D.BOne r) (List.ofFn (fun i : Fin 9 =>
    finalStep (D.BOne r) (D.KOne (layer i) (pair i)) (D.LOne r (pair i))))

private def measureTwo (D : Data) : Tree :=
  .alice D.P2 D.P2 [finalStep D.P2 D.KTwo D.LTwo]

private def spinOne (D : Data) : Tree :=
  .bob D.P1 1 [measureOne D 0, measureOne D 1, measureOne D 2, .leaf (failure D.P1 (1-D.P1))]

private def spinTwo (D : Data) : Tree :=
  .bob D.P2 1 [measureTwo D, .leaf (failure D.P2 (1-D.P2))]

def protocol (D : Data) : Tree :=
  .alice 1 1 [.leaf (failure D.P0 1), spinOne D, spinTwo D]

private theorem gram_psd (K : Kraus) : (gram K).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

private theorem finalStep_valid {B : Effect} {K L : Kraus} (hB : B.PosSemidef)
    (hR : (B - gram L).PosSemidef) : (finalStep B K L).Valid := by
  unfold finalStep
  refine .bob (gram_psd _) hB ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact .leaf ⟨gram_psd _,gram_psd _,fun _ => ⟨rfl,rfl⟩⟩ (Or.inl rfl)
    · exact .leaf ⟨gram_psd _,hR,by simp [failure]⟩ (Or.inr rfl)
  · intro i
    fin_cases i <;> rfl
  · change (∑ i : Fin 2, _) = _
    simp [Fin.sum_univ_succ, Tree.node, success, failure, gram]

private theorem sumKOne_flat {D : Data} (h : D.Valid) :
    (∑ i : Fin 9, gram (D.KOne (layer i) (pair i))) = D.P1 := by
  rw [← h.sumKOne]
  rw [← Fintype.sum_prod_type (fun p : Fin 3 × Fin 3 => gram (D.KOne p.1 p.2))]
  apply Fintype.sum_equiv (finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9).symm
  intro i
  have he (p : Fin 3 × Fin 3) :
      (layer (finProdFinEquiv p : Fin 9), pair (finProdFinEquiv p : Fin 9)) = p := by
    revert p
    decide
  have hi := he ((finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9).symm i)
  rw [Equiv.apply_symm_apply] at hi
  simp only [← hi]

private theorem measureOne_valid {D : Data} (h : D.Valid) (r : Fin 3) :
    (measureOne D r).Valid := by
  unfold measureOne
  refine .alice h.pos1 (h.posBOne r) ?_ ?_ ?_
  · intro i
    rw [Fin.getElem_fin]
    rw [List.getElem_ofFn]
    exact finalStep_valid (h.posBOne r) (h.LOneRemainder r _)
  · intro i
    rw [Fin.getElem_fin]
    rw [List.getElem_ofFn]
    rfl
  · have hs := sumKOne_flat h
    convert hs using 1
    refine Fintype.sum_equiv (finCongr List.length_ofFn) _ _ ?_
    intro i
    rw [Fin.getElem_fin, List.getElem_ofFn]
    rfl

private theorem measureTwo_valid {D : Data} (h : D.Valid) : (measureTwo D).Valid := by
  unfold measureTwo
  refine .alice h.pos2 h.pos2 ?_ ?_ ?_
  · intro i
    fin_cases i
    exact finalStep_valid h.pos2 h.LTwoRemainder
  · intro i
    fin_cases i
    rfl
  · change (∑ i : Fin 1, _) = _
    simpa [Fin.sum_univ_succ, finalStep, Tree.node] using h.KTwoComplete

private theorem spinOne_valid {D : Data} (h : D.Valid) : (spinOne D).Valid := by
  unfold spinOne
  refine .bob h.pos1 .one ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact measureOne_valid h 0
    · exact measureOne_valid h 1
    · exact measureOne_valid h 2
    · exact .leaf ⟨h.pos1,h.complement1,by simp [failure]⟩ (Or.inr rfl)
  · intro i
    fin_cases i <;> rfl
  · change (∑ i : Fin 4, ([measureOne D 0, measureOne D 1, measureOne D 2,
      .leaf (failure D.P1 (1-D.P1))][i]).node.B) = 1
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change D.BOne 0 + (D.BOne 1 + (D.BOne 2 + (1-D.P1))) = 1
    have hs := h.sumBOne
    simp [Fin.sum_univ_succ] at hs
    rw [← add_assoc (D.BOne 1), ← add_assoc]
    rw [← add_assoc] at hs
    rw [← add_assoc (D.BOne 0), hs]
    abel

private theorem spinTwo_valid {D : Data} (h : D.Valid) : (spinTwo D).Valid := by
  unfold spinTwo
  refine .bob h.pos2 .one ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact measureTwo_valid h
    · exact .leaf ⟨h.pos2,h.complement2,by simp [failure]⟩ (Or.inr rfl)
  · intro i
    fin_cases i <;> rfl
  · change (∑ i : Fin 2, ([measureTwo D, .leaf (failure D.P2 (1-D.P2))][i]).node.B) = 1
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change D.P2 + (1-D.P2) = 1
    abel

theorem protocol_valid {D : Data} (h : D.Valid) : (protocol D).Valid := by
  unfold protocol
  refine .alice .one .one ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact .leaf ⟨h.pos0,.one,by simp [failure]⟩ (Or.inr rfl)
    · exact spinOne_valid h
    · exact spinTwo_valid h
  · intro i
    fin_cases i <;> rfl
  · change (∑ i : Fin 3, ([.leaf (failure D.P0 1), spinOne D, spinTwo D][i]).node.A) = 1
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change D.P0 + (D.P1 + D.P2) = 1
    rw [← add_assoc, h.sumRoot]

def kind (D : Data) (h : History) : Fin 4 := ((protocol D).walk h).node.kind
def A (D : Data) (h : History) : Effect := ((protocol D).walk h).node.A
def B (D : Data) (h : History) : Effect := ((protocol D).walk h).node.B
def K (D : Data) (h : History) : Kraus := ((protocol D).walk h).node.K
def L (D : Data) (h : History) : Kraus := ((protocol D).walk h).node.L

theorem isInstrument {D : Data} (h : D.Valid) :
    IsInstrument (kind D) (A D) (B D) (K D) (L D) :=
  Tree.instrument (protocol_valid h) rfl rfl

def successOne (r l p : Fin 3) : History := [1,r.val,3*l.val+p.val,0]
def successTwo : History := [2,0,0,0]

private theorem walk_successTwo (D : Data) :
    ((protocol D).walk successTwo).node = success D.KTwo D.LTwo := rfl

@[simp] theorem K_successTwo (D : Data) : K D successTwo = D.KTwo := rfl
@[simp] theorem L_successTwo (D : Data) : L D successTwo = D.LTwo := rfl
@[simp] theorem kind_successTwo (D : Data) : kind D successTwo = 2 := rfl

private theorem walk_successOne (D : Data) (r l p : Fin 3) :
    ((protocol D).walk (successOne r l p)).node = success (D.KOne l p) (D.LOne r p) := by
  fin_cases r <;> fin_cases l <;> fin_cases p <;> rfl

@[simp] theorem K_successOne (D : Data) (r l p : Fin 3) :
    K D (successOne r l p) = D.KOne l p :=
  congrArg Node.K (walk_successOne D r l p)

@[simp] theorem L_successOne (D : Data) (r l p : Fin 3) :
    L D (successOne r l p) = D.LOne r p :=
  congrArg Node.L (walk_successOne D r l p)

@[simp] theorem kind_successOne (D : Data) (r l p : Fin 3) : kind D (successOne r l p) = 2 :=
  congrArg Node.kind (walk_successOne D r l p)


private theorem failure_kind (A B : Effect) (h : History) :
    ((Tree.leaf (failure A B)).walk h).node.kind = 3 := by
  induction h generalizing A B with
  | nil => rfl
  | cons i h ih =>
    change ((Tree.leaf (failure 0 0)).walk h).node.kind = 3
    exact ih 0 0

private theorem finalStep_success {B : Effect} {K L : Kraus} {h : History}
    (hh : ((finalStep B K L).walk h).node.kind = 2) : h = [0] := by
  rcases h with _ | ⟨i, h⟩
  · change (1 : Fin 4) = 2 at hh
    contradiction
  rcases i with _ | ⟨i⟩
  · rcases h with _ | ⟨j, h⟩
    · rfl
    · change ((Tree.leaf (failure 0 0)).walk h).node.kind = 2 at hh
      rw [failure_kind] at hh
      contradiction
  · rcases i with _ | ⟨i⟩
    · change ((Tree.leaf (failure (gram K) (B-gram L))).walk h).node.kind = 2 at hh
      rw [failure_kind] at hh
      contradiction
    · change ((Tree.leaf (failure (gram K) 0)).walk h).node.kind = 2 at hh
      rw [failure_kind] at hh
      contradiction

private theorem measureOne_success (D : Data) (r : Fin 3) {h : History}
    (hh : ((measureOne D r).walk h).node.kind = 2) :
    ∃ l p : Fin 3, h = [3*l.val+p.val,0] := by
  rcases h with _ | ⟨i,h⟩
  · change (0 : Fin 4) = 2 at hh
    contradiction
  change (((measureOne D r).next i).walk h).node.kind = 2 at hh
  by_cases hi : i < 9
  · have hnext : (measureOne D r).next i =
        finalStep (D.BOne r) (D.KOne (layer ⟨i,hi⟩) (pair ⟨i,hi⟩))
          (D.LOne r (pair ⟨i,hi⟩)) := by
      have h' : i < (List.ofFn (fun j : Fin 9 =>
          finalStep (D.BOne r) (D.KOne (layer j) (pair j)) (D.LOne r (pair j)))).length := by
        simpa using hi
      simp only [measureOne, Tree.next, List.getElem?_eq_getElem h', List.getElem_ofFn,
        Option.getD_some]
    rw [hnext] at hh
    rw [finalStep_success hh]
    refine ⟨layer ⟨i,hi⟩,pair ⟨i,hi⟩,?_⟩
    have he : i = 3 * ((layer ⟨i,hi⟩).val) + (pair ⟨i,hi⟩).val := by
      change i = 3 * (i/3) + i%3
      omega
    rw [← he]
  · have hnext : (measureOne D r).next i = .leaf (failure 0 (D.BOne r)) := by
      have h' : (List.ofFn (fun j : Fin 9 =>
          finalStep (D.BOne r) (D.KOne (layer j) (pair j)) (D.LOne r (pair j)))).length ≤ i := by
        simpa using Nat.le_of_not_gt hi
      simp only [measureOne, Tree.next, List.getElem?_eq_none h', Option.getD_none]
    rw [hnext, failure_kind] at hh
    contradiction

private theorem measureTwo_success (D : Data) {h : History}
    (hh : ((measureTwo D).walk h).node.kind = 2) : h = [0,0] := by
  rcases h with _ | ⟨i,h⟩
  · change (0 : Fin 4) = 2 at hh
    contradiction
  rcases i with _ | ⟨i⟩
  · change ((finalStep D.P2 D.KTwo D.LTwo).walk h).node.kind = 2 at hh
    rw [finalStep_success hh]
  · change ((Tree.leaf (failure 0 D.P2)).walk h).node.kind = 2 at hh
    rw [failure_kind] at hh
    contradiction

private theorem spinOne_success (D : Data) {h : History}
    (hh : ((spinOne D).walk h).node.kind = 2) :
    ∃ r l p : Fin 3, h = [r.val,3*l.val+p.val,0] := by
  rcases h with _ | ⟨i,h⟩
  · change (1 : Fin 4) = 2 at hh
    contradiction
  rcases i with _ | ⟨_ | ⟨_ | ⟨_ | ⟨i⟩⟩⟩⟩
  · obtain ⟨l,p,hp⟩ := measureOne_success D 0 hh
    exact ⟨0,l,p,hp ▸ rfl⟩
  · obtain ⟨l,p,hp⟩ := measureOne_success D 1 hh
    exact ⟨1,l,p,hp ▸ rfl⟩
  · obtain ⟨l,p,hp⟩ := measureOne_success D 2 hh
    exact ⟨2,l,p,hp ▸ rfl⟩
  · change ((Tree.leaf (failure D.P1 (1-D.P1))).walk h).node.kind = 2 at hh
    rw [failure_kind] at hh
    contradiction
  · change ((Tree.leaf (failure D.P1 0)).walk h).node.kind = 2 at hh
    rw [failure_kind] at hh
    contradiction

private theorem spinTwo_success (D : Data) {h : History}
    (hh : ((spinTwo D).walk h).node.kind = 2) : h = [0,0,0] := by
  rcases h with _ | ⟨i,h⟩
  · change (1 : Fin 4) = 2 at hh
    contradiction
  rcases i with _ | ⟨_ | ⟨i⟩⟩
  · have he := measureTwo_success D hh
    rw [he]
  · change ((Tree.leaf (failure D.P2 (1-D.P2))).walk h).node.kind = 2 at hh
    rw [failure_kind] at hh
    contradiction
  · change ((Tree.leaf (failure D.P2 0)).walk h).node.kind = 2 at hh
    rw [failure_kind] at hh
    contradiction

theorem kind_eq_success (D : Data) (h : History) :
    kind D h = 2 ↔ (∃ r l p : Fin 3, h = successOne r l p) ∨ h = successTwo := by
  constructor
  · intro hh
    rcases h with _ | ⟨i,h⟩
    · change (0 : Fin 4) = 2 at hh
      contradiction
    rcases i with _ | ⟨_ | ⟨_ | ⟨i⟩⟩⟩
    · change ((Tree.leaf (failure D.P0 1)).walk h).node.kind = 2 at hh
      rw [failure_kind] at hh
      contradiction
    · obtain ⟨r,l,p,he⟩ := spinOne_success D hh
      exact Or.inl ⟨r,l,p,he ▸ rfl⟩
    · have he := spinTwo_success D hh
      exact Or.inr (he ▸ rfl)
    · change ((Tree.leaf (failure 0 1)).walk h).node.kind = 2 at hh
      rw [failure_kind] at hh
      contradiction
  · rintro (⟨r,l,p,rfl⟩ | rfl)
    · exact kind_successOne D r l p
    · exact kind_successTwo D

private def successHistory : (Fin 3 × Fin 3 × Fin 3) ⊕ Unit → History
  | .inl ⟨r,l,p⟩ => successOne r l p
  | .inr _ => successTwo

private theorem successHistory_inj : Function.Injective successHistory := by
  rintro (⟨r,l,p⟩ | ⟨⟩) (⟨r',l',p'⟩ | ⟨⟩) h
  · have hr := congrArg (fun h : History => h[1]?) h
    have hp := congrArg (fun h : History => h[2]?) h
    change some r.val = some r'.val at hr
    change some (3*l.val+p.val) = some (3*l'.val+p'.val) at hp
    injection hr with hr
    injection hp with hp
    have hL : l.val = l'.val := by omega
    have hP : p.val = p'.val := by omega
    rw [Fin.ext hr, Fin.ext hL, Fin.ext hP]
  · simp [successHistory, successOne, successTwo] at h
  · simp [successHistory, successOne, successTwo] at h
  · rfl

theorem successHasSum {R : Type*} [AddCommMonoid R] [TopologicalSpace R]
    (D : Data) (f : History → R) :
    HasSum (fun h => if kind D h = 2 then f h else 0)
      ((∑ r : Fin 3, ∑ l : Fin 3, ∑ p : Fin 3, f (successOne r l p)) + f successTwo) := by
  let g : History → R := fun h => if kind D h = 2 then f h else 0
  have hg (h : History) (hn : h ∉ Set.range successHistory) : g h = 0 := by
    by_cases h2 : kind D h = 2
    · rcases (kind_eq_success D h).mp h2 with ⟨r,l,p,hr⟩ | hr
      · exact False.elim (hn ⟨.inl ⟨r,l,p⟩,hr.symm⟩)
      · exact False.elim (hn ⟨.inr (),hr.symm⟩)
    · simp [g,h2]
  apply (successHistory_inj.hasSum_iff hg).mp
  have hsum := hasSum_fintype (g ∘ successHistory)
  convert hsum using 1
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, g, successHistory]

theorem successTsum (D : Data) (f : History → ℝ) :
    (∑' h : History, if kind D h = 2 then f h else 0) =
      (∑ r : Fin 3, ∑ l : Fin 3, ∑ p : Fin 3, f (successOne r l p)) + f successTwo :=
  (successHasSum D f).tsum_eq

end FourCopy.FiniteInstrument
