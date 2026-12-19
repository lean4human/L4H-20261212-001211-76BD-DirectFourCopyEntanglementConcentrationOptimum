import BellPairAttainment

open Matrix

namespace FourCopy

abbrev QubitWords := (Fin 2 × Fin 2) × (Fin 2 × Fin 2)

/-- The computational order lists words from 0000 to 1111. -/
def wordIndex : QubitWords ≃ Fin 16 :=
  (Equiv.prodCongr finProdFinEquiv finProdFinEquiv).trans finProdFinEquiv

/-- Integer columns of the three sectors, transposed to make each basis vector readable.
Columns are ordered as the five symmetric weights, then three multiplicities for each
of weights one, two and three, then the two complementary-edge columns. -/
def schurRows : Matrix (Fin 16) (Fin 16) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, -2, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, -3, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 0, 0, 0;
     0, 0, 0, -2, 0, 1, -1, 0, 0, 1, -1, 0, 2, 0, 0, 0;
     0, 0, 0, -2, 0, -2, 2, 0, 0, -2, 2, 0, 2, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 2, 0, 0;
     0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 3, 0;
     0, 0, 0, 1, 0, -1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 1, -2, 0, 0, -2, 1, 0, 1, 0, 0, 0]

def schurNormSq : Fin 16 → ℤ :=
  ![1, 4, 6, 4, 1, 2, 6, 12, 4, 12, 24, 2, 6, 12, 4, 12]

theorem schurRows_orthogonal (i j : Fin 16) :
    (∑ w, schurRows i w * schurRows j w) =
      if i = j then schurNormSq i else 0 := by
  revert i j
  decide +kernel

theorem schurNormSq_pos (i : Fin 16) : 0 < schurNormSq i := by
  revert i
  decide +kernel

/-- Real normalized Schur rows, indexed in the frozen computational product order. -/
noncomputable def schurBasis (i : Fin 16) (w : QubitWords) : ℝ :=
  (schurRows i (wordIndex w) : ℝ) / Real.sqrt (schurNormSq i)

theorem schurBasis_orthonormal (i j : Fin 16) :
    (∑ w, schurBasis i w * schurBasis j w) = if i = j then 1 else 0 := by
  have hi : 0 < (schurNormSq i : ℝ) := by exact_mod_cast schurNormSq_pos i
  have hSum : (∑ w : QubitWords,
      (schurRows i (wordIndex w) : ℝ) * (schurRows j (wordIndex w) : ℝ)) =
      if i = j then (schurNormSq i : ℝ) else 0 := by
    rw [wordIndex.sum_comp (fun w => (schurRows i w : ℝ) * (schurRows j w : ℝ))]
    exact_mod_cast schurRows_orthogonal i j
  simp only [schurBasis, div_mul_div_comm, ← Finset.sum_div, hSum]
  by_cases hij : i = j
  · subst j
    simp only [ite_true, ← pow_two, Real.sq_sqrt hi.le, div_self hi.ne']
  · simp [hij]

/-- Sum of the rank-one real projectors, expressed as a single square matrix. -/
theorem schurBasis_complete :
    let U : Matrix QubitWords QubitWords ℝ :=
      Matrix.of fun i j => schurBasis (wordIndex i) j
    Uᵀ * U = 1 := by
  let U : Matrix QubitWords QubitWords ℝ := Matrix.of fun i j => schurBasis (wordIndex i) j
  have hu : U * Uᵀ = 1 := by
    ext i j
    change (∑ k, schurBasis (wordIndex i) k * schurBasis (wordIndex j) k) = _
    rw [schurBasis_orthonormal, Matrix.one_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
  exact mul_eq_one_comm.mp hu

end FourCopy
