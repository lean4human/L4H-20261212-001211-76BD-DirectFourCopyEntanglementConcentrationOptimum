import UpperProjection
import SymProjection
import Completeness

open Matrix
open scoped BigOperators Kronecker ComplexOrder

namespace FourCopy.Upper

noncomputable section

open Heca.FourCopy (fourTensor fourTensor_apply symProjector weightProduct)

def residual (C : Input) : Matrix Q Q ℂ :=
  fourTensor C - symProjector * fourTensor C * symProjector

theorem residual_normSq (C : Input) (hC : normalized C) :
    (∑ a : Q, ∑ b : Q, ‖residual C a b‖^2) =
      3*weightProduct C-(weightProduct C)^2 := by
  let P := symProjector
  let R : Matrix Q Q ℂ := 1-P
  let F := fourTensor C
  have hproject : P*F*P = P*F := Heca.FourCopy.projected_eq_oneSide C
  have hres : residual C = R*F := by
    change F-P*F*P = (1-P)*F
    rw [hproject, Matrix.sub_mul, Matrix.one_mul]
  have hAdj : Rᴴ = R := by
    simp only [R, P, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Heca.FourCopy.symProjector_hermitian]
  have hIdem : R*R = R := by
    change (1-P)*(1-P) = 1-P
    have hP : P*P = P := Heca.FourCopy.symProjector_idempotent
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP, sub_self, sub_zero]
  have hGram : F*Fᴴ = fourTensor (C*Cᴴ) := Heca.FourCopy.fourTensor_gram C
  have hReduced :
      (residual C * (residual C)ᴴ).trace =
        (fourTensor (C*Cᴴ)).trace - (P*fourTensor (C*Cᴴ)).trace := by
    rw [hres, Matrix.conjTranspose_mul, hAdj]
    calc
      (R*F*(Fᴴ*R)).trace = ((R*(F*Fᴴ))*R).trace := by noncomm_ring
      _ = ((R*R)*(F*Fᴴ)).trace := Matrix.trace_mul_cycle _ _ _
      _ = _ := by
        rw [hIdem, hGram]
        dsimp only [R]
        rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.one_mul]
  have htr : (C*Cᴴ).trace = 1 := by
    rw [Heca.FourCopy.trace_gram, show (∑ i : Fin 2, ∑ j : Fin 2, ‖C i j‖^2)=1 from hC]
    simp
  have hfull : (fourTensor (C*Cᴴ)).trace = 1 := by
    simp [fourTensor, Matrix.trace_kronecker, htr]
  have hprojected : (P*fourTensor (C*Cᴴ)).trace =
      1-3*(weightProduct C : ℂ)+(weightProduct C : ℂ)^2 := by
    rw [show P = symProjector from rfl, Heca.FourCopy.traceSym_fourTensor, htr,
      Heca.FourCopy.det_gram]
    simp [weightProduct]
  rw [Heca.FourCopy.normSq_trace, hfull, hprojected] at hReduced
  have hr := congrArg Complex.re hReduced
  have hreal : (∑ a : Q, ∑ b : Q, ‖residual C a b‖^2) =
      1-(1-3*weightProduct C+(weightProduct C)^2) := by
    simpa only [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_pow, Complex.ofReal_re] using hr
  linarith only [hreal]

/-- The frozen instrument fields force every successful branch to use only
the complementary projection of the four-copy state. -/
theorem universal_upper (kind : List ℕ → Fin 4)
    (A B : List ℕ → Matrix Q Q ℂ) (K L : List ℕ → Kraus)
    (hPSD : ∀ h, (A h).PosSemidef ∧ (B h).PosSemidef)
    (hSuccess : ∀ h, kind h = 2 →
      A h = (K h)ᴴ*K h ∧ B h = (L h)ᴴ*L h)
    (hComplete : ∀ row column : Q×Q,
      HasSum (fun h : List ℕ =>
        if kind h = 2 ∨ kind h = 3 then A h row.1 column.1 * B h row.2 column.2 else 0)
        (if row = column then 1 else 0))
    (hUniversal : ∀ C : Input, normalized C → ∀ h, kind h=2 → bellOutput (K h) (L h) C)
    (C : Input) (hC : normalized C) :
    (∑' h : List ℕ, if kind h=2 then
      ∑ i : Fin 2, ∑ j : Fin 2, ‖outputAmp (K h) (L h) C i j‖^2 else 0) ≤
      3*weightProduct C-(weightProduct C)^2 := by
  have hbound := success_output_tsum_le kind A B K L hPSD hSuccess hComplete (residual C)
  rw [residual_normSq C hC] at hbound
  convert hbound using 1
  apply tsum_congr
  intro h
  by_cases hh : kind h=2
  · simp only [ite_eq_left hh]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hKill := outputOnMatrix_sub_symmetric (K h) (L h)
      (fun C' hC' => hUniversal C' hC' h hh)
      (fun k => (Heca.FourCopy.multiplicity k)⁻¹) (fourTensor C) i j
    have hOn : outputOn (K h) (L h) (residual C) i j =
        outputOnMatrix (K h) (L h) (fourTensor C) i j := hKill
    rw [hOn]
    simp only [outputOnMatrix, outputAmp, fourTensor_apply, inputAmp]
  · simp only [ite_eq_right hh]

end

end FourCopy.Upper
