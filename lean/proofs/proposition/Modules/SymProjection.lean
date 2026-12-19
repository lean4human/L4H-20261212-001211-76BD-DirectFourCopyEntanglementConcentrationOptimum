import SymWeight

open scoped BigOperators Matrix Kronecker
open Matrix

namespace Heca.FourCopy

noncomputable section

local instance : Fintype (Equiv.Perm (Fin 4)) := fintypePerm

def word (a : Q) : Fin 4 → Fin 2 := ![a.1.1,a.1.2,a.2.1,a.2.2]

def unword (a : Fin 4 → Fin 2) : Q := ((a 0,a 1),(a 2,a 3))

theorem word_unword (a : Fin 4 → Fin 2) : word (unword a)=a := by
  funext i
  fin_cases i <;> rfl

theorem unword_word (a : Q) : unword (word a)=a := by
  rcases a with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rfl

def permWord (σ : Equiv.Perm (Fin 4)) : Q ≃ Q where
  toFun a := unword (fun i => word a (σ i))
  invFun a := unword (fun i => word a (σ.symm i))
  left_inv a := by simp only [word_unword, Equiv.apply_symm_apply, unword_word]
  right_inv a := by simp only [word_unword, Equiv.symm_apply_apply, unword_word]

theorem word_permWord (σ : Equiv.Perm (Fin 4)) (a : Q) (i : Fin 4) :
    word (permWord σ a) i=word a (σ i) := by
  change word (unword (fun j => word a (σ j))) i = _
  rw [word_unword]

theorem fourTensor_prod (C : Input) (a b : Q) :
    fourTensor C a b=∏ i : Fin 4, C (word a i) (word b i) := by
  rw [fourTensor_apply,Fin.prod_univ_four]
  simp [word,mul_assoc]

theorem fourTensor_perm (C : Input) (σ : Equiv.Perm (Fin 4)) (a b : Q) :
    fourTensor C (permWord σ a) (permWord σ b)=fourTensor C a b := by
  rw [fourTensor_prod,fourTensor_prod]
  simp only [word_permWord]
  exact Equiv.prod_comp σ (fun i : Fin 4 => C (word a i) (word b i))

def permMatrix (σ : Equiv.Perm (Fin 4)) : Matrix Q Q ℂ :=
  Matrix.of fun a b => if b=permWord σ a then 1 else 0

theorem permMatrix_commute (C : Input) (σ : Equiv.Perm (Fin 4)) :
    fourTensor C*permMatrix σ=permMatrix σ*fourTensor C := by
  ext a b
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [permMatrix,Matrix.of_apply,mul_ite,ite_mul,mul_one,mul_zero,one_mul,zero_mul]
  have he (i : Q) : b=permWord σ i ↔ i=(permWord σ).symm b := by
    rw [(permWord σ).eq_symm_apply]
    exact eq_comm
  simp_rw [he]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have h := fourTensor_perm C σ a ((permWord σ).symm b)
  rw [(permWord σ).apply_symm_apply] at h
  exact h.symm

/-- The size of a weight class of four binary slots. -/
private def multiplicityNat (k : ℕ) : ℕ := if k=0 ∨ k=4 then 1 else if k=2 then 6 else 4

private def permCount (a b : Q) : ℕ :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => b=permWord σ a)).card

private theorem permutation_count : ∀ a b : Q,
    permCount a b * multiplicityNat (weight a) = if weight a=weight b then 24 else 0 := by
  decide +kernel

private theorem weight_count : ∀ a : Q,
    (Finset.univ.filter (fun b : Q => weight b = weight a)).card = multiplicityNat (weight a) := by
  decide +kernel

private theorem multiplicity_cast (k : ℕ) : (multiplicityNat k : ℂ) = multiplicity k := by
  simp only [multiplicityNat, multiplicity]
  split_ifs <;> norm_num

private theorem multiplicity_ne_zero (k : ℕ) : multiplicity k ≠ 0 := by
  simp only [multiplicity]
  split_ifs <;> norm_num

theorem symProjector_eq_average :
    symProjector=(24:ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin 4), permMatrix σ := by
  ext a b
  simp only [symProjector,Matrix.of_apply,Matrix.smul_apply,Matrix.sum_apply,
    smul_eq_mul,permMatrix,Finset.sum_ite,Finset.sum_const,nsmul_eq_mul,mul_one,mul_zero,add_zero]
  rw [← div_eq_inv_mul]
  change (if weight a=weight b then (multiplicity (weight a))⁻¹ else 0) =
    (permCount a b : ℂ) / 24
  have h := permutation_count a b
  by_cases he : weight a=weight b
  · rw [ite_eq_left he] at h ⊢
    have hc : (permCount a b : ℂ) * (multiplicityNat (weight a) : ℂ) = 24 := by
      exact_mod_cast h
    rw [multiplicity_cast] at hc
    apply (eq_div_iff (by norm_num : (24 : ℂ) ≠ 0)).2
    rw [← hc, mul_left_comm, inv_mul_cancel₀ (multiplicity_ne_zero (weight a)), mul_one]
  · rw [ite_eq_right he] at h ⊢
    have hm : multiplicityNat (weight a) ≠ 0 := by
      simpa only [multiplicityNat] using (show (if weight a=0 ∨ weight a=4 then 1 else
        if weight a=2 then 6 else 4 : ℕ) ≠ 0 by split_ifs <;> decide)
    have hz := (Nat.mul_eq_zero.mp h).resolve_right hm
    simp [hz]

theorem fourTensor_sym_commute (C : Input) :
    fourTensor C*symProjector=symProjector*fourTensor C := by
  rw [symProjector_eq_average,Matrix.mul_smul,Matrix.smul_mul]
  simp only [Matrix.mul_sum,Matrix.sum_mul,permMatrix_commute]

theorem symProjector_hermitian : symProjectorᴴ=symProjector := by
  ext a b
  simp only [Matrix.conjTranspose_apply,symProjector,Matrix.of_apply]
  by_cases h : weight a=weight b
  · rw [ite_eq_left h,ite_eq_left h.symm,h]
    simp only [multiplicity]
    split_ifs <;> norm_num
  · rw [ite_eq_right h,ite_eq_right (Ne.symm h),star_zero]

theorem symProjector_idempotent : symProjector*symProjector=symProjector := by
  ext a b
  rw [Matrix.mul_apply]
  change ∑ i : Q, (if weight a=weight i then (multiplicity (weight a))⁻¹ else 0) *
    (if weight i=weight b then (multiplicity (weight i))⁻¹ else 0) =
    if weight a=weight b then (multiplicity (weight a))⁻¹ else 0
  by_cases h : weight a=weight b
  · rw [ite_eq_left h, ← h]
    have he (i : Q) : (if weight a=weight i then (multiplicity (weight a))⁻¹ else 0) *
        (if weight i=weight a then (multiplicity (weight i))⁻¹ else 0) =
        if weight i=weight a then (multiplicity (weight a))⁻¹ * (multiplicity (weight a))⁻¹ else 0 := by
      by_cases hi : weight i=weight a
      · simp [hi]
      · simp [hi, Ne.symm hi]
    simp only [he, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero,
      weight_count, multiplicity_cast, ← mul_assoc, mul_inv_cancel₀ (multiplicity_ne_zero _), one_mul]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : weight a=weight i
    · simp [hi, show weight i ≠ weight b from fun hh => h (hi.trans hh)]
    · simp [hi]

theorem fourTensor_gram (C : Input) :
    fourTensor C*(fourTensor C)ᴴ=fourTensor (C*Cᴴ) := by
  simp only [fourTensor,Matrix.conjTranspose_kronecker,Matrix.mul_kronecker_mul]

def projected (C : Input) : Matrix Q Q ℂ := symProjector*fourTensor C*symProjector

theorem projected_eq_oneSide (C : Input) :
    projected C=symProjector*fourTensor C := by
  rw [projected,Matrix.mul_assoc,fourTensor_sym_commute,← Matrix.mul_assoc,
    symProjector_idempotent]

theorem normSq_trace {ι κ : Type*} [Fintype ι] [Fintype κ] (X : Matrix ι κ ℂ) :
    (X*Xᴴ).trace = ((∑ i : ι, ∑ j : κ, ‖X i j‖^2 : ℝ) : ℂ) := by
  simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.mul_conj']

end

end Heca.FourCopy
