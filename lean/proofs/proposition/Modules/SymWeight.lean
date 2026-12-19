import Mathlib

open scoped BigOperators Matrix Kronecker ComplexOrder
open Matrix

namespace Heca.FourCopy

noncomputable section

abbrev Q := (Fin 2 × Fin 2) × (Fin 2 × Fin 2)
abbrev Input := Matrix (Fin 2) (Fin 2) ℂ

def fourTensor (C : Input) : Matrix Q Q ℂ := (C ⊗ₖ C) ⊗ₖ (C ⊗ₖ C)

theorem fourTensor_apply (C : Input) (a b : Q) :
    fourTensor C a b =
      C a.1.1 b.1.1 * C a.1.2 b.1.2 * C a.2.1 b.2.1 * C a.2.2 b.2.2 := by
  simp [fourTensor, Matrix.kroneckerMap_apply, mul_assoc]

def weight (a : Q) : ℕ := a.1.1.val+a.1.2.val+a.2.1.val+a.2.2.val

def multiplicity (k : ℕ) : ℂ := if k=0 ∨ k=4 then 1 else if k=2 then 6 else 4

def symProjector : Matrix Q Q ℂ :=
  Matrix.of fun a b => if weight a=weight b then (multiplicity (weight a))⁻¹ else 0

def tracePolynomial (R : Input) : ℂ :=
  let a := R 0 0
  let b := R 0 1
  let c := R 1 0
  let d := R 1 1
  a^4+a^3*d+a^2*d^2+a*d^3+d^4+
    (3*a^2+4*a*d+3*d^2)*b*c+(b*c)^2

theorem tracePolynomial_eq (R : Input) :
    tracePolynomial R = R.trace^4-3*R.trace^2*R.det+R.det^2 := by
  simp [tracePolynomial,Matrix.trace_fin_two,Matrix.det_fin_two]
  ring

theorem traceSym_fourTensor (R : Input) :
    (symProjector * fourTensor R).trace =
      R.trace^4-3*R.trace^2*R.det+R.det^2 := by
  rw [← tracePolynomial_eq]
  norm_num [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
    symProjector,weight,multiplicity,fourTensor_apply,tracePolynomial]
  ring

theorem trace_gram (C : Input) :
    (C*Cᴴ).trace = ((∑ i : Fin 2, ∑ j : Fin 2, ‖C i j‖^2 : ℝ) : ℂ) := by
  simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.mul_conj']

theorem det_gram (C : Input) :
    (C*Cᴴ).det = ((‖C 0 0*C 1 1-C 0 1*C 1 0‖^2 : ℝ) : ℂ) := by
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_fin_two]
  simpa using Complex.mul_conj' (C 0 0*C 1 1-C 0 1*C 1 0)

def weightProduct (C : Input) : ℝ := ‖C 0 0*C 1 1-C 0 1*C 1 0‖^2

theorem normalized_tracePolynomial (C : Input)
    (hC : (∑ i : Fin 2, ∑ j : Fin 2, ‖C i j‖^2)=1) :
    (tracePolynomial (C*Cᴴ)).re=1-3*weightProduct C+(weightProduct C)^2 := by
  rw [tracePolynomial_eq,trace_gram,det_gram,hC]
  norm_num [weightProduct, Complex.sub_re, Complex.add_re, Complex.mul_re, pow_two]

theorem schmidt_polynomial (p q : ℝ) (h : p+q=1) :
    p^4+p^3*q+p^2*q^2+p*q^3+q^4 = 1-3*(p*q)+(p*q)^2 := by
  have e : p^4+p^3*q+p^2*q^2+p*q^3+q^4 = (p+q)^4-3*(p+q)^2*(p*q)+(p*q)^2 := by ring
  rw [e,h]
  ring

end

end Heca.FourCopy
