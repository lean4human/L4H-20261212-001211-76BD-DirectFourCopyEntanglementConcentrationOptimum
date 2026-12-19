import Protocol
import FourCopySuccess

open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace FourCopy.FiniteInstrument

private noncomputable def basisRow (i : Fin 16) (a : Q) : ℂ := (FourCopy.schurBasis i a : ℂ)

private noncomputable def projection (i : Fin 16) : Effect :=
  Matrix.vecMulVec (basisRow i) (star (basisRow i))

private theorem projection_psd (i : Fin 16) : (projection i).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

private theorem projection_complete : (∑ i : Fin 16, projection i) = 1 := by
  ext a b
  have h := congrArg (fun A : Matrix Q Q ℝ => A a b) FourCopy.schurBasis_complete
  change (∑ q : Q, FourCopy.schurBasis (FourCopy.wordIndex q) a *
    FourCopy.schurBasis (FourCopy.wordIndex q) b) = (1 : Matrix Q Q ℝ) a b at h
  rw [FourCopy.wordIndex.sum_comp (fun i =>
    FourCopy.schurBasis i a * FourCopy.schurBasis i b)] at h
  simp only [Matrix.one_apply] at h ⊢
  have h' := congrArg Complex.ofReal h
  push_cast at h'
  by_cases hab : a = b <;>
    simpa [projection, basisRow, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, hab]
      using h'

private noncomputable def symmetric : Effect := ∑ i : Fin 5, projection ⟨i.val,by omega⟩

private noncomputable def bobLayer (l : Fin 3) : Effect :=
  ∑ t : Fin 3, projection (FourCopy.spinOneIndex l t)

private noncomputable def spinOneEffect : Effect := ∑ l : Fin 3, bobLayer l

private noncomputable def spinZeroEffect : Effect :=
  ∑ t : Fin 2, projection (FourCopy.spinZeroIndex t)

private theorem root_complete : symmetric + spinOneEffect + spinZeroEffect = 1 := by
  rw [← projection_complete]
  simp only [symmetric, spinOneEffect, spinZeroEffect, bobLayer,
    Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  abel

private theorem symmetric_psd : symmetric.PosSemidef :=
  Matrix.posSemidef_sum Finset.univ (fun i _ => projection_psd ⟨i.val,by omega⟩)

private theorem bobLayer_psd (l : Fin 3) : (bobLayer l).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ (fun t _ => projection_psd (FourCopy.spinOneIndex l t))

private theorem spinOne_psd : spinOneEffect.PosSemidef :=
  Matrix.posSemidef_sum Finset.univ (fun l _ => bobLayer_psd l)

private theorem spinZero_psd : spinZeroEffect.PosSemidef :=
  Matrix.posSemidef_sum Finset.univ (fun t _ => projection_psd (FourCopy.spinZeroIndex t))

private theorem complement_one_psd : (1-spinOneEffect).PosSemidef := by
  rw [← root_complete, show symmetric + spinOneEffect + spinZeroEffect - spinOneEffect =
      symmetric + spinZeroEffect by abel]
  exact symmetric_psd.add spinZero_psd

private theorem complement_zero_psd : (1-spinZeroEffect).PosSemidef := by
  rw [← root_complete, add_sub_cancel_right]
  exact symmetric_psd.add spinOne_psd

private theorem LOne_gram (l p : Fin 3) :
    gram (FourCopy.LOne l p) = ∑ i : Fin 2, projection (FourCopy.spinOneIndex l (FourCopy.pairIndex p i)) := by
  ext a b
  simp [gram, FourCopy.LOne, projection, basisRow, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply]

private theorem pairScale_product : FourCopy.pairScale * star FourCopy.pairScale = (1/2 : ℂ) := by
  have hreal : star FourCopy.pairScale = FourCopy.pairScale := by simp [FourCopy.pairScale]
  rw [hreal]
  have h : (Real.sqrt (1/2 : ℝ))^2 = 1/2 := Real.sq_sqrt (by norm_num)
  unfold FourCopy.pairScale
  rw [← Complex.ofReal_mul, ← pow_two, h]
  norm_num

private theorem KOne_gram (l p : Fin 3) :
    gram (FourCopy.KOne l p) = (1/2 : ℂ) • gram (FourCopy.LOne l p) := by
  have h : FourCopy.KOne l p = FourCopy.pairScale • FourCopy.LOne l p := by
    ext i a
    rfl
  rw [h]
  simp only [gram, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, pairScale_product]

private theorem KTwo_gram : gram FourCopy.KTwo = spinZeroEffect := by
  ext a b
  simp [gram, FourCopy.KTwo, spinZeroEffect, projection, basisRow,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
    Pi.star_apply]

private theorem sumKOne_layer (l : Fin 3) : (∑ p : Fin 3, gram (FourCopy.KOne l p)) = bobLayer l := by
  rw [bobLayer]
  simp [KOne_gram, LOne_gram, Fin.sum_univ_three, Fin.sum_univ_two, FourCopy.pairIndex]
  module

private theorem LOne_remainder (r p : Fin 3) : (bobLayer r - gram (FourCopy.LOne r p)).PosSemidef := by
  let omitted : Fin 3 → Fin 3 := ![2,1,0]
  have e : bobLayer r - gram (FourCopy.LOne r p) = projection (FourCopy.spinOneIndex r (omitted p)) := by
    rw [LOne_gram, bobLayer, Fin.sum_univ_three, Fin.sum_univ_two]
    fin_cases p <;> simp [FourCopy.pairIndex, omitted]
  rw [e]
  exact projection_psd _

/-- The physical local effects and the exact successful Schur Kraus factors. -/
noncomputable def schurData : Data where
  P0 := symmetric
  P1 := spinOneEffect
  P2 := spinZeroEffect
  BOne := bobLayer
  KOne := FourCopy.KOne
  LOne := FourCopy.LOne
  KTwo := FourCopy.KTwo
  LTwo := FourCopy.LTwo

theorem schurData_valid : schurData.Valid where
  pos0 := symmetric_psd
  pos1 := spinOne_psd
  pos2 := spinZero_psd
  sumRoot := root_complete
  posBOne := bobLayer_psd
  sumBOne := rfl
  complement1 := complement_one_psd
  complement2 := complement_zero_psd
  sumKOne := by simp [schurData, sumKOne_layer, spinOneEffect]
  LOneRemainder := LOne_remainder
  KTwoComplete := KTwo_gram
  LTwoRemainder := by
    change (spinZeroEffect - gram FourCopy.LTwo).PosSemidef
    rw [FourCopy.LTwo, KTwo_gram, sub_self]
    exact .zero

theorem schur_isInstrument :
    IsInstrument (kind schurData) (A schurData) (B schurData) (K schurData) (L schurData) :=
  isInstrument schurData_valid

end FourCopy.FiniteInstrument
