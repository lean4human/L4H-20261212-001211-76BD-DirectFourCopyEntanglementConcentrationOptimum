import Mathlib

open Matrix
open scoped Matrix ComplexOrder

namespace FourCopy

/-- The three two-coordinate outcomes in the rank-three multiplicity space. -/
def pairIndex : Fin 3 → Fin 2 → Fin 3 := ![![0, 1], ![0, 2], ![1, 2]]

/-- The unweighted coordinate selector, also used as Bob's successful Kraus map. -/
def pairSelector (p : Fin 3) : Matrix (Fin 2) (Fin 3) ℂ :=
  Matrix.of fun i j => if pairIndex p i = j then 1 else 0

/-- Alice's row scale for each of the three two-coordinate outcomes. -/
noncomputable def pairScale : ℂ := (Real.sqrt (1 / 2 : ℝ) : ℂ)

private theorem pairScale_sq : pairScale * pairScale = 1 / 2 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
  unfold pairScale
  rw [← Complex.ofReal_mul, ← pow_two, hs]
  push_cast
  rfl

noncomputable def alicePair (p : Fin 3) : Matrix (Fin 2) (Fin 3) ℂ :=
  pairScale • pairSelector p

theorem pair_projection_complete :
    ∑ p : Fin 3, (alicePair p)ᴴ * alicePair p = 1 := by
  have hreal : star pairScale = pairScale := by
    simp [pairScale]
  simp only [alicePair, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hreal, pairScale_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.sum_apply, Matrix.mul_apply,
      pairSelector, pairIndex, Matrix.one_apply]

theorem pair_bell_output (p : Fin 3) (c : ℂ) :
    alicePair p * (c • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * (pairSelector p)ᵀ =
      (pairScale * c) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp only [alicePair, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  rw [mul_comm c pairScale]
  apply congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (pairScale * c) • A)
  ext i j
  fin_cases p <;> fin_cases i <;> fin_cases j <;>
    norm_num [pairSelector, pairIndex, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

/-- The tensor square in the normalized symmetric basis. -/
noncomputable def symmetricSquare (a b c e : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![a ^ 2, (Real.sqrt 2 : ℂ) * a * b, b ^ 2;
    (Real.sqrt 2 : ℂ) * a * c, a * e + b * c, (Real.sqrt 2 : ℂ) * b * e;
    c ^ 2, (Real.sqrt 2 : ℂ) * c * e, e ^ 2]

/-- The norm identity for the symmetric square and the one-dimensional alternating square. -/
theorem symmetricSquare_normSq (a b c e : ℂ) :
    (∑ i, ∑ j, Complex.normSq (symmetricSquare a b c e i j)) +
      Complex.normSq (a * e - b * c) =
    (Complex.normSq a + Complex.normSq b + Complex.normSq c + Complex.normSq e) ^ 2 := by
  have hr : Real.sqrt 2 * Real.sqrt 2 = 2 := by
    rw [← pow_two, Real.sq_sqrt (by norm_num)]
  have hn : Complex.normSq (Real.sqrt 2 : ℂ) = 2 := Complex.normSq_ofReal _ |>.trans hr
  simp only [Fin.sum_univ_three, symmetricSquare, Matrix.of_apply, Matrix.cons_val_zero,
    Fin.isValue, pow_two]
  change Complex.normSq (a*a) + Complex.normSq ((Real.sqrt 2 : ℂ)*a*b) + Complex.normSq (b*b) +
     (Complex.normSq ((Real.sqrt 2 : ℂ)*a*c) + Complex.normSq (a*e+b*c) +
      Complex.normSq ((Real.sqrt 2 : ℂ)*b*e)) +
     (Complex.normSq (c*c) + Complex.normSq ((Real.sqrt 2 : ℂ)*c*e) + Complex.normSq (e*e)) +
     Complex.normSq (a*e-b*c) = _
  simp only [Complex.normSq_mul, hn]
  simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im]
  ring

end FourCopy
