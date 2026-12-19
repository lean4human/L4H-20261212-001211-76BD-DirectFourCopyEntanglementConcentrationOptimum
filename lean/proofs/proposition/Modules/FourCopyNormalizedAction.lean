import FourCopySchurAction

open Matrix

namespace FourCopy

abbrev Input := Matrix (Fin 2) (Fin 2) ℂ
abbrev LeafKraus := Matrix (Fin 2) QubitWords ℂ

def determinant (C : Input) : ℂ := C 0 0 * C 1 1 - C 0 1 * C 1 0

noncomputable def symmetricBlock (C : Input) : Matrix (Fin 3) (Fin 3) ℂ :=
  symmetricSquare (C 0 0) (C 0 1) (C 1 0) (C 1 1)

private def layerNormSq : Fin 3 → ℝ := ![1, 2, 1]
private def multiplicityNormSq : Fin 3 → ℝ := ![2, 6, 12]

private theorem spinOneNormSq (r k : Fin 3) :
    (schurNormSq (spinOneIndex r k) : ℝ) = layerNormSq r * multiplicityNormSq k := by
  fin_cases r <;> fin_cases k <;>
    norm_num [schurNormSq, spinOneIndex, layerNormSq, multiplicityNormSq]

private theorem layerNormSq_nonneg (r : Fin 3) : 0 ≤ layerNormSq r := by
  fin_cases r <;> norm_num [layerNormSq]

private theorem layerSymmetricScaling (C : Input) (l r : Fin 3) :
    rawSymmetricSquare C l r * (Real.sqrt (layerNormSq l) : ℂ) =
      symmetricBlock C l r * (Real.sqrt (layerNormSq r) : ℂ) := by
  have hroot : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  fin_cases l <;> fin_cases r <;>
    norm_num [rawSymmetricSquare, symmetricBlock, symmetricSquare, layerNormSq] <;>
    ring_nf <;> rw [pow_two, hroot]

private noncomputable def basisNorm (i : Fin 16) : ℂ := (Real.sqrt (schurNormSq i : ℝ) : ℂ)

private theorem basisNorm_ne_zero (i : Fin 16) : basisNorm i ≠ 0 := by
  have hp : 0 < (schurNormSq i : ℝ) := by exact_mod_cast schurNormSq_pos i
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'

private theorem basis_cast (i : Fin 16) (w : QubitWords) :
    (schurBasis i w : ℂ) = (schurRows i (wordIndex w) : ℂ) / basisNorm i := by
  simp [schurBasis, basisNorm]

private theorem normalized_spinOne_coefficient (C : Input) (l r k : Fin 3) :
    rawSymmetricSquare C l r * basisNorm (spinOneIndex l k) =
      symmetricBlock C l r * basisNorm (spinOneIndex r k) := by
  unfold basisNorm
  rw [spinOneNormSq l k, spinOneNormSq r k, Real.sqrt_mul (layerNormSq_nonneg l),
    Real.sqrt_mul (layerNormSq_nonneg r), Complex.ofReal_mul, Complex.ofReal_mul,
    ← mul_assoc, ← mul_assoc, layerSymmetricScaling]

theorem spinZero_action (C : Input) (k : Fin 2) (a : QubitWords) :
    (∑ b, fourCopyAmp C a b * (schurBasis (spinZeroIndex k) b : ℂ)) =
      determinant C ^ 2 * (schurBasis (spinZeroIndex k) a : ℂ) := by
  simp only [basis_cast, ← mul_div_assoc, ← Finset.sum_div, determinant]
  rw [spinZero_raw_action]

theorem spinOne_action (C : Input) (r k : Fin 3) (a : QubitWords) :
    (∑ b, fourCopyAmp C a b * (schurBasis (spinOneIndex r k) b : ℂ)) =
      determinant C * ∑ l : Fin 3, symmetricBlock C l r * (schurBasis (spinOneIndex l k) a : ℂ) := by
  simp only [basis_cast, ← mul_div_assoc, ← Finset.sum_div, determinant]
  rw [spinOne_raw_action, mul_div_assoc, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  have h1 := basisNorm_ne_zero (spinOneIndex r k)
  have h2 := basisNorm_ne_zero (spinOneIndex l k)
  field_simp
  rw [mul_right_comm (rawSymmetricSquare C l r), normalized_spinOne_coefficient]
  ring

/-- The matrix entry of the four-copy tensor in the normalized Schur basis. -/
noncomputable def schurEntry (C : Input) (i j : Fin 16) : ℂ :=
  ∑ a : QubitWords, ∑ b : QubitWords, (schurBasis i a : ℂ) *
    (schurBasis j b : ℂ) * fourCopyAmp C a b

private theorem complex_schur_orthogonal (i j : Fin 16) :
    (∑ a : QubitWords, (schurBasis i a : ℂ) * (schurBasis j a : ℂ)) =
      if i = j then 1 else 0 := by
  have h := congrArg (fun x : ℝ => (x : ℂ)) (schurBasis_orthonormal i j)
  by_cases hij : i = j <;> push_cast at h <;> simpa [hij] using h

theorem spinZero_entry (C : Input) (i j : Fin 2) :
    schurEntry C (spinZeroIndex i) (spinZeroIndex j) =
      if i = j then determinant C ^ 2 else 0 := by
  unfold schurEntry
  simp_rw [mul_assoc, mul_comm (schurBasis (spinZeroIndex j) _ : ℂ), ← Finset.mul_sum,
    spinZero_action, mul_left_comm _ (determinant C ^ 2), ← Finset.mul_sum,
    complex_schur_orthogonal]
  have hidx : (spinZeroIndex i = spinZeroIndex j) ↔ i = j := by
    constructor
    · intro h
      have hv := congrArg Fin.val h
      apply Fin.ext
      dsimp [spinZeroIndex] at hv
      omega
    · rintro rfl
      rfl
  by_cases hij : i = j <;> simp [hidx, hij]

theorem spinOne_entry (C : Input) (l r i j : Fin 3) :
    schurEntry C (spinOneIndex l i) (spinOneIndex r j) =
      if i = j then determinant C * symmetricBlock C l r else 0 := by
  unfold schurEntry
  simp_rw [mul_assoc, mul_comm (schurBasis (spinOneIndex r j) _ : ℂ), ← Finset.mul_sum,
    spinOne_action, mul_left_comm _ (determinant C), ← Finset.mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm (schurBasis (spinOneIndex l i) _ : ℂ),
    ← Finset.mul_sum, complex_schur_orthogonal]
  have hidx (v : Fin 3) : spinOneIndex l i = spinOneIndex v j ↔ l = v ∧ i = j := by
    constructor
    · intro h
      have hv := congrArg Fin.val h
      dsimp [spinOneIndex] at hv
      exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  by_cases hij : i = j
  · subst i
    simp [hidx]
  · simp [hidx, hij]

end FourCopy
