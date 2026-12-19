import FourCopyNormalizedAction

open Matrix

namespace FourCopy

noncomputable def KOne (l p : Fin 3) : LeafKraus :=
  Matrix.of fun i a => pairScale * (schurBasis (spinOneIndex l (pairIndex p i)) a : ℂ)
noncomputable def LOne (r p : Fin 3) : LeafKraus :=
  Matrix.of fun j b => (schurBasis (spinOneIndex r (pairIndex p j)) b : ℂ)
noncomputable def KTwo : LeafKraus :=
  Matrix.of fun i a => (schurBasis (spinZeroIndex i) a : ℂ)
noncomputable def LTwo : LeafKraus := KTwo

def outputAmp (K L : LeafKraus) (C : Input) (i j : Fin 2) : ℂ :=
  ∑ a : QubitWords, ∑ b : QubitWords, K i a * L j b * fourCopyAmp C a b

private theorem pairIndex_injective (p : Fin 3) : Function.Injective (pairIndex p) := by
  revert p
  decide +kernel

theorem spinOne_output (C : Input) (r l p : Fin 3) (i j : Fin 2) :
    outputAmp (KOne l p) (LOne r p) C i j =
      if i = j then pairScale * determinant C * symmetricBlock C l r else 0 := by
  have h : outputAmp (KOne l p) (LOne r p) C i j =
      pairScale * schurEntry C (spinOneIndex l (pairIndex p i)) (spinOneIndex r (pairIndex p j)) := by
    simp only [outputAmp, KOne, LOne, Matrix.of_apply, schurEntry, Finset.mul_sum, mul_assoc]
  rw [h, spinOne_entry]
  by_cases hij : i = j
  · subst j
    simp [mul_assoc]
  · have hpair : pairIndex p i ≠ pairIndex p j := fun e => hij (pairIndex_injective p e)
    simp [hij, hpair]

theorem spinZero_output (C : Input) (i j : Fin 2) :
    outputAmp KTwo LTwo C i j =
      if i = j then determinant C ^ 2 else 0 := by
  change schurEntry C (spinZeroIndex i) (spinZeroIndex j) = _
  exact spinZero_entry C i j

def normalized (C : Input) : Prop :=
  (∑ i, ∑ j, ‖C i j‖ ^ 2) = 1

noncomputable def successWeight (K L : LeafKraus) (C : Input) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ‖outputAmp K L C i j‖ ^ 2

private theorem pairScale_normSq : Complex.normSq pairScale = 1 / 2 := by
  unfold pairScale
  rw [Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt (by norm_num)]

theorem spinOne_successWeight (C : Input) (r l p : Fin 3) :
    successWeight (KOne l p) (LOne r p) C =
      Complex.normSq (determinant C) * Complex.normSq (symmetricBlock C l r) := by
  simp [successWeight, Fin.sum_univ_two, spinOne_output, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_mul, pairScale_normSq]
  ring

theorem spinZero_successWeight (C : Input) :
    successWeight KTwo LTwo C = 2 * Complex.normSq (determinant C) ^ 2 := by
  simp [successWeight, Fin.sum_univ_two, spinZero_output, pow_two]
  rw [Complex.normSq_eq_norm_sq]
  ring

/-- The sum over the 27 spin-one successes and the one spin-zero success. -/
theorem successWeights_total (C : Input) (hC : normalized C) :
    (∑ r : Fin 3, ∑ l : Fin 3, ∑ p : Fin 3, successWeight (KOne l p) (LOne r p) C) +
      successWeight KTwo LTwo C =
      3 * Complex.normSq (determinant C) - Complex.normSq (determinant C) ^ 2 := by
  have hSym := symmetricSquare_normSq (C 0 0) (C 0 1) (C 1 0) (C 1 1)
  simp only [normalized, ← Complex.normSq_eq_norm_sq, Fin.sum_univ_two] at hC
  have hC' : Complex.normSq (C 0 0) + Complex.normSq (C 0 1) +
      Complex.normSq (C 1 0) + Complex.normSq (C 1 1) = 1 := by linarith only [hC]
  rw [hC', one_pow] at hSym
  have hs : (∑ l, ∑ r, Complex.normSq (symmetricBlock C l r)) =
      1 - Complex.normSq (determinant C) := eq_sub_of_add_eq hSym
  simp only [spinOne_successWeight, spinZero_successWeight, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  simp only [← mul_assoc, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))]
  rw [hs]
  ring

end FourCopy
