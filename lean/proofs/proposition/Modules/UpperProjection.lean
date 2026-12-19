import SymmetricRows

open Matrix
open scoped BigOperators

namespace FourCopy.Upper

def outputOnMatrix (K L : Kraus) (X : Matrix Q Q ℂ) (i j : Fin 2) : ℂ :=
  ∑ a : Q, ∑ b : Q, K i a * L j b * X a b

theorem outputOnMatrix_eq_mul (K L : Kraus) (X : Matrix Q Q ℂ) (i j : Fin 2) :
    outputOnMatrix K L X i j = (K * X * Lᵀ) i j := by
  simp only [outputOnMatrix, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

def weightProjector (c : ℕ → ℂ) : Matrix Q Q ℂ :=
  Matrix.of fun a b => if weight a = weight b then c (weight a) else 0

theorem weightProjector_transpose (c : ℕ → ℂ) :
    (weightProjector c)ᵀ = weightProjector c := by
  ext a b
  by_cases h : weight a = weight b
  · simp [weightProjector, h]
  · simp [weightProjector, h, Ne.symm h]

theorem mul_weightProjector_eq_zero (K : Kraus) (c : ℕ → ℂ)
    (hK : ∀ i n, weightRow K i n = 0) : K * weightProjector c = 0 := by
  ext i b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  calc
    _ = weightRow K i (weightIndex b) * c (weight b) := by
      simp only [weightRow, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      have hindex : weightIndex a = weightIndex b ↔ weight a = weight b := Fin.ext_iff
      by_cases h : weight a = weight b
      · simp [weightProjector, h, hindex]
      · simp [weightProjector, h, hindex]
    _ = 0 := by rw [hK, zero_mul]

/-- A Bell-producing local leaf kills the two-sided weight projection.
Consequently its output depends only on the complementary amplitude matrix. -/
theorem outputOnMatrix_sub_symmetric (K L : Kraus)
    (huniv : ∀ C : Input, normalized C → bellOutput K L C)
    (c : ℕ → ℂ) (X : Matrix Q Q ℂ) (i j : Fin 2) :
    let P := weightProjector c
    outputOnMatrix K L (X - P*X*P) i j = outputOnMatrix K L X i j := by
  let P := weightProjector c
  change outputOnMatrix K L (X-P*X*P) i j = outputOnMatrix K L X i j
  simp only [outputOnMatrix_eq_mul]
  have hzero : K*(P*X*P)*Lᵀ = 0 := by
    rcases bellOutput_weightRows_zero K L huniv with hK | hL
    · have h : K*P = 0 := mul_weightProjector_eq_zero K c hK
      rw [← Matrix.mul_assoc K (P*X), ← Matrix.mul_assoc K P, h,
        Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
    · have h : L*P = 0 := mul_weightProjector_eq_zero L c hL
      have ht : P*Lᵀ = 0 := by
        have hP : Pᵀ = P := weightProjector_transpose c
        simpa only [Matrix.transpose_mul, Matrix.transpose_zero, hP]
          using congrArg Matrix.transpose h
      calc
        _ = (K*(P*X))*(P*Lᵀ) := by
          rw [← Matrix.mul_assoc K (P*X) P, Matrix.mul_assoc (K*(P*X)) P Lᵀ]
        _ = 0 := by rw [ht, Matrix.mul_zero]
  rw [Matrix.mul_sub, Matrix.sub_mul, hzero, sub_zero]

end FourCopy.Upper
