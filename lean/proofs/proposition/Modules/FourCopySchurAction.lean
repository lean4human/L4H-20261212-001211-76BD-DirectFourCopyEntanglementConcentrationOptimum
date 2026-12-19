import FourCopySchurBasis

open Matrix

namespace FourCopy

/-- The coefficient of the four tensor copies in the frozen product order. -/
def fourCopyAmp (C : Matrix (Fin 2) (Fin 2) ℂ) (a b : QubitWords) : ℂ :=
  C a.1.1 b.1.1 * C a.1.2 b.1.2 * C a.2.1 b.2.1 * C a.2.2 b.2.2

def spinOneIndex (r k : Fin 3) : Fin 16 := ⟨5 + 3 * r.val + k.val, by omega⟩

def spinZeroIndex (k : Fin 2) : Fin 16 := ⟨14 + k.val, by omega⟩

def rawSymmetricSquare (C : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  !![C 0 0 ^ 2, 2 * C 0 0 * C 0 1, C 0 1 ^ 2;
     C 0 0 * C 1 0, C 0 0 * C 1 1 + C 0 1 * C 1 0, C 0 1 * C 1 1;
     C 1 0 ^ 2, 2 * C 1 0 * C 1 1, C 1 1 ^ 2]

private theorem spinOne_row_000 (C : Matrix (Fin 2) (Fin 2) ℂ) (a₂ a₃ a₄ : Fin 2) :
    (∑ b : QubitWords, fourCopyAmp C ((0, a₂), (a₃, a₄)) b * (schurRows (spinOneIndex 0 0) (wordIndex b) : ℂ)) =
      (C 0 0 * C 1 1 - C 0 1 * C 1 0) *
        ∑ l : Fin 3, rawSymmetricSquare C l 0 *
          (schurRows (spinOneIndex l 0) (wordIndex ((0, a₂), (a₃, a₄))) : ℂ) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, fourCopyAmp]
  fin_cases a₂ <;> fin_cases a₃ <;> fin_cases a₄ <;>
    simp [schurRows, spinOneIndex, rawSymmetricSquare, wordIndex, finProdFinEquiv, Equiv.prodCongr] <;> ring
private theorem spinOne_row_001 (C : Matrix (Fin 2) (Fin 2) ℂ) (a₂ a₃ a₄ : Fin 2) :
    (∑ b : QubitWords, fourCopyAmp C ((1, a₂), (a₃, a₄)) b * (schurRows (spinOneIndex 0 0) (wordIndex b) : ℂ)) =
      (C 0 0 * C 1 1 - C 0 1 * C 1 0) *
        ∑ l : Fin 3, rawSymmetricSquare C l 0 *
          (schurRows (spinOneIndex l 0) (wordIndex ((1, a₂), (a₃, a₄))) : ℂ) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, fourCopyAmp]
  fin_cases a₂ <;> fin_cases a₃ <;> fin_cases a₄ <;>
    simp [schurRows, spinOneIndex, rawSymmetricSquare, wordIndex, finProdFinEquiv, Equiv.prodCongr] <;> ring
private theorem spinOne_row_010 (C : Matrix (Fin 2) (Fin 2) ℂ) (a₂ a₃ a₄ : Fin 2) :
    (∑ b : QubitWords, fourCopyAmp C ((0, a₂), (a₃, a₄)) b * (schurRows (spinOneIndex 0 1) (wordIndex b) : ℂ)) =
      (C 0 0 * C 1 1 - C 0 1 * C 1 0) *
        ∑ l : Fin 3, rawSymmetricSquare C l 0 *
          (schurRows (spinOneIndex l 1) (wordIndex ((0, a₂), (a₃, a₄))) : ℂ) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, fourCopyAmp]
  fin_cases a₂ <;> fin_cases a₃ <;> fin_cases a₄ <;>
    simp [schurRows, spinOneIndex, rawSymmetricSquare, wordIndex, finProdFinEquiv, Equiv.prodCongr] <;> ring
private theorem spinOne_row_011 (C : Matrix (Fin 2) (Fin 2) ℂ) (a₂ a₃ a₄ : Fin 2) :
    (∑ b : QubitWords, fourCopyAmp C ((1, a₂), (a₃, a₄)) b * (schurRows (spinOneIndex 0 1) (wordIndex b) : ℂ)) =
      (C 0 0 * C 1 1 - C 0 1 * C 1 0) *
        ∑ l : Fin 3, rawSymmetricSquare C l 0 *
          (schurRows (spinOneIndex l 1) (wordIndex ((1, a₂), (a₃, a₄))) : ℂ) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, fourCopyAmp]
  fin_cases a₂ <;> fin_cases a₃ <;> fin_cases a₄ <;>
    simp [schurRows, spinOneIndex, rawSymmetricSquare, wordIndex, finProdFinEquiv, Equiv.prodCongr] <;> ring
private theorem spinOne_row_020 (C : Matrix (Fin 2) (Fin 2) ℂ) (a₂ a₃ a₄ : Fin 2) :
    (∑ b : QubitWords, fourCopyAmp C ((0, a₂), (a₃, a₄)) b * (schurRows (spinOneIndex 0 2) (wordIndex b) : ℂ)) =
      (C 0 0 * C 1 1 - C 0 1 * C 1 0) *
        ∑ l : Fin 3, rawSymmetricSquare C l 0 *
          (schurRows (spinOneIndex l 2) (wordIndex ((0, a₂), (a₃, a₄))) : ℂ) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, fourCopyAmp]
  fin_cases a₂ <;> fin_cases a₃ <;> fin_cases a₄ <;>
    simp [schurRows, spinOneIndex, rawSymmetricSquare, wordIndex, finProdFinEquiv, Equiv.prodCongr] <;> ring
private theorem spinOne_row_021 (C : Matrix (Fin 2) (Fin 2) ℂ) (a₂ a₃ a₄ : Fin 2) :
    (∑ b : QubitWords, fourCopyAmp C ((1, a₂), (a₃, a₄)) b * (schurRows (spinOneIndex 0 2) (wordIndex b) : ℂ)) =
      (C 0 0 * C 1 1 - C 0 1 * C 1 0) *
        ∑ l : Fin 3, rawSymmetricSquare C l 0 *
          (schurRows (spinOneIndex l 2) (wordIndex ((1, a₂), (a₃, a₄))) : ℂ) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, fourCopyAmp]
  fin_cases a₂ <;> fin_cases a₃ <;> fin_cases a₄ <;>
    simp [schurRows, spinOneIndex, rawSymmetricSquare, wordIndex, finProdFinEquiv, Equiv.prodCongr] <;> ring
private theorem spinOne_row_100 (C : Matrix (Fin 2) (Fin 2) ℂ) (a₂ a₃ a₄ : Fin 2) :
    (∑ b : QubitWords, fourCopyAmp C ((0, a₂), (a₃, a₄)) b * (schurRows (spinOneIndex 1 0) (wordIndex b) : ℂ)) =
      (C 0 0 * C 1 1 - C 0 1 * C 1 0) *
        ∑ l : Fin 3, rawSymmetricSquare C l 1 *
          (schurRows (spinOneIndex l 0) (wordIndex ((0, a₂), (a₃, a₄))) : ℂ) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, fourCopyAmp]
  fin_cases a₂ <;> fin_cases a₃ <;> fin_cases a₄ <;>
    simp [schurRows, spinOneIndex, rawSymmetricSquare, wordIndex, finProdFinEquiv, Equiv.prodCongr] <;> ring
private theorem spinOne_row_101 (C : Matrix (Fin 2) (Fin 2) ℂ) (a₂ a₃ a₄ : Fin 2) :
    (∑ b : QubitWords, fourCopyAmp C ((1, a₂), (a₃, a₄)) b * (schurRows (spinOneIndex 1 0) (wordIndex b) : ℂ)) =
      (C 0 0 * C 1 1 - C 0 1 * C 1 0) *
        ∑ l : Fin 3, rawSymmetricSquare C l 1 *
          (schurRows (spinOneIndex l 0) (wordIndex ((1, a₂), (a₃, a₄))) : ℂ) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, fourCopyAmp]
  fin_cases a₂ <;> fin_cases a₃ <;> fin_cases a₄ <;>
    simp [schurRows, spinOneIndex, rawSymmetricSquare, wordIndex, finProdFinEquiv, Equiv.prodCongr] <;> ring
private theorem spinOne_row_110 (C : Matrix (Fin 2) (Fin 2) ℂ) (a₂ a₃ a₄ : Fin 2) :
    (∑ b : QubitWords, fourCopyAmp C ((0, a₂), (a₃, a₄)) b * (schurRows (spinOneIndex 1 1) (wordIndex b) : ℂ)) =
      (C 0 0 * C 1 1 - C 0 1 * C 1 0) *
        ∑ l : Fin 3, rawSymmetricSquare C l 1 *
          (schurRows (spinOneIndex l 1) (wordIndex ((0, a₂), (a₃, a₄))) : ℂ) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, fourCopyAmp]
  fin_cases a₂ <;> fin_cases a₃ <;> fin_cases a₄ <;>
    simp [schurRows, spinOneIndex, rawSymmetricSquare, wordIndex, finProdFinEquiv, Equiv.prodCongr] <;> ring
private theorem spinOne_row_111 (C : Matrix (Fin 2) (Fin 2) ℂ) (a₂ a₃ a₄ : Fin 2) :
    (∑ b : QubitWords, fourCopyAmp C ((1, a₂), (a₃, a₄)) b * (schurRows (spinOneIndex 1 1) (wordIndex b) : ℂ)) =
      (C 0 0 * C 1 1 - C 0 1 * C 1 0) *
        ∑ l : Fin 3, rawSymmetricSquare C l 1 *
          (schurRows (spinOneIndex l 1) (wordIndex ((1, a₂), (a₃, a₄))) : ℂ) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, fourCopyAmp]
  fin_cases a₂ <;> fin_cases a₃ <;> fin_cases a₄ <;>
    simp [schurRows, spinOneIndex, rawSymmetricSquare, wordIndex, finProdFinEquiv, Equiv.prodCongr] <;> ring
private theorem spinOne_row_120 (C : Matrix (Fin 2) (Fin 2) ℂ) (a₂ a₃ a₄ : Fin 2) :
    (∑ b : QubitWords, fourCopyAmp C ((0, a₂), (a₃, a₄)) b * (schurRows (spinOneIndex 1 2) (wordIndex b) : ℂ)) =
      (C 0 0 * C 1 1 - C 0 1 * C 1 0) *
        ∑ l : Fin 3, rawSymmetricSquare C l 1 *
          (schurRows (spinOneIndex l 2) (wordIndex ((0, a₂), (a₃, a₄))) : ℂ) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, fourCopyAmp]
  fin_cases a₂ <;> fin_cases a₃ <;> fin_cases a₄ <;>
    simp [schurRows, spinOneIndex, rawSymmetricSquare, wordIndex, finProdFinEquiv, Equiv.prodCongr] <;> ring
private theorem spinOne_row_121 (C : Matrix (Fin 2) (Fin 2) ℂ) (a₂ a₃ a₄ : Fin 2) :
    (∑ b : QubitWords, fourCopyAmp C ((1, a₂), (a₃, a₄)) b * (schurRows (spinOneIndex 1 2) (wordIndex b) : ℂ)) =
      (C 0 0 * C 1 1 - C 0 1 * C 1 0) *
        ∑ l : Fin 3, rawSymmetricSquare C l 1 *
          (schurRows (spinOneIndex l 2) (wordIndex ((1, a₂), (a₃, a₄))) : ℂ) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, fourCopyAmp]
  fin_cases a₂ <;> fin_cases a₃ <;> fin_cases a₄ <;>
    simp [schurRows, spinOneIndex, rawSymmetricSquare, wordIndex, finProdFinEquiv, Equiv.prodCongr] <;> ring
private theorem spinOne_row_200 (C : Matrix (Fin 2) (Fin 2) ℂ) (a₂ a₃ a₄ : Fin 2) :
    (∑ b : QubitWords, fourCopyAmp C ((0, a₂), (a₃, a₄)) b * (schurRows (spinOneIndex 2 0) (wordIndex b) : ℂ)) =
      (C 0 0 * C 1 1 - C 0 1 * C 1 0) *
        ∑ l : Fin 3, rawSymmetricSquare C l 2 *
          (schurRows (spinOneIndex l 0) (wordIndex ((0, a₂), (a₃, a₄))) : ℂ) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, fourCopyAmp]
  fin_cases a₂ <;> fin_cases a₃ <;> fin_cases a₄ <;>
    simp [schurRows, spinOneIndex, rawSymmetricSquare, wordIndex, finProdFinEquiv, Equiv.prodCongr] <;> ring
private theorem spinOne_row_201 (C : Matrix (Fin 2) (Fin 2) ℂ) (a₂ a₃ a₄ : Fin 2) :
    (∑ b : QubitWords, fourCopyAmp C ((1, a₂), (a₃, a₄)) b * (schurRows (spinOneIndex 2 0) (wordIndex b) : ℂ)) =
      (C 0 0 * C 1 1 - C 0 1 * C 1 0) *
        ∑ l : Fin 3, rawSymmetricSquare C l 2 *
          (schurRows (spinOneIndex l 0) (wordIndex ((1, a₂), (a₃, a₄))) : ℂ) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, fourCopyAmp]
  fin_cases a₂ <;> fin_cases a₃ <;> fin_cases a₄ <;>
    simp [schurRows, spinOneIndex, rawSymmetricSquare, wordIndex, finProdFinEquiv, Equiv.prodCongr] <;> ring
private theorem spinOne_row_210 (C : Matrix (Fin 2) (Fin 2) ℂ) (a₂ a₃ a₄ : Fin 2) :
    (∑ b : QubitWords, fourCopyAmp C ((0, a₂), (a₃, a₄)) b * (schurRows (spinOneIndex 2 1) (wordIndex b) : ℂ)) =
      (C 0 0 * C 1 1 - C 0 1 * C 1 0) *
        ∑ l : Fin 3, rawSymmetricSquare C l 2 *
          (schurRows (spinOneIndex l 1) (wordIndex ((0, a₂), (a₃, a₄))) : ℂ) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, fourCopyAmp]
  fin_cases a₂ <;> fin_cases a₃ <;> fin_cases a₄ <;>
    simp [schurRows, spinOneIndex, rawSymmetricSquare, wordIndex, finProdFinEquiv, Equiv.prodCongr] <;> ring
private theorem spinOne_row_211 (C : Matrix (Fin 2) (Fin 2) ℂ) (a₂ a₃ a₄ : Fin 2) :
    (∑ b : QubitWords, fourCopyAmp C ((1, a₂), (a₃, a₄)) b * (schurRows (spinOneIndex 2 1) (wordIndex b) : ℂ)) =
      (C 0 0 * C 1 1 - C 0 1 * C 1 0) *
        ∑ l : Fin 3, rawSymmetricSquare C l 2 *
          (schurRows (spinOneIndex l 1) (wordIndex ((1, a₂), (a₃, a₄))) : ℂ) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, fourCopyAmp]
  fin_cases a₂ <;> fin_cases a₃ <;> fin_cases a₄ <;>
    simp [schurRows, spinOneIndex, rawSymmetricSquare, wordIndex, finProdFinEquiv, Equiv.prodCongr] <;> ring
private theorem spinOne_row_220 (C : Matrix (Fin 2) (Fin 2) ℂ) (a₂ a₃ a₄ : Fin 2) :
    (∑ b : QubitWords, fourCopyAmp C ((0, a₂), (a₃, a₄)) b * (schurRows (spinOneIndex 2 2) (wordIndex b) : ℂ)) =
      (C 0 0 * C 1 1 - C 0 1 * C 1 0) *
        ∑ l : Fin 3, rawSymmetricSquare C l 2 *
          (schurRows (spinOneIndex l 2) (wordIndex ((0, a₂), (a₃, a₄))) : ℂ) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, fourCopyAmp]
  fin_cases a₂ <;> fin_cases a₃ <;> fin_cases a₄ <;>
    simp [schurRows, spinOneIndex, rawSymmetricSquare, wordIndex, finProdFinEquiv, Equiv.prodCongr] <;> ring
private theorem spinOne_row_221 (C : Matrix (Fin 2) (Fin 2) ℂ) (a₂ a₃ a₄ : Fin 2) :
    (∑ b : QubitWords, fourCopyAmp C ((1, a₂), (a₃, a₄)) b * (schurRows (spinOneIndex 2 2) (wordIndex b) : ℂ)) =
      (C 0 0 * C 1 1 - C 0 1 * C 1 0) *
        ∑ l : Fin 3, rawSymmetricSquare C l 2 *
          (schurRows (spinOneIndex l 2) (wordIndex ((1, a₂), (a₃, a₄))) : ℂ) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, fourCopyAmp]
  fin_cases a₂ <;> fin_cases a₃ <;> fin_cases a₄ <;>
    simp [schurRows, spinOneIndex, rawSymmetricSquare, wordIndex, finProdFinEquiv, Equiv.prodCongr] <;> ring
/-- The nine spin-one columns transform in three equal determinant-weighted blocks. -/
theorem spinOne_raw_action (C : Matrix (Fin 2) (Fin 2) ℂ) (r k : Fin 3)
    (a : QubitWords) :
    (∑ b : QubitWords, fourCopyAmp C a b * (schurRows (spinOneIndex r k) (wordIndex b) : ℂ)) =
      (C 0 0 * C 1 1 - C 0 1 * C 1 0) *
        ∑ l : Fin 3, rawSymmetricSquare C l r *
          (schurRows (spinOneIndex l k) (wordIndex a) : ℂ) := by
  rcases a with ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩⟩
  fin_cases r <;> fin_cases k <;> fin_cases a₁
  · exact spinOne_row_000 C a₂ a₃ a₄
  · exact spinOne_row_001 C a₂ a₃ a₄
  · exact spinOne_row_010 C a₂ a₃ a₄
  · exact spinOne_row_011 C a₂ a₃ a₄
  · exact spinOne_row_020 C a₂ a₃ a₄
  · exact spinOne_row_021 C a₂ a₃ a₄
  · exact spinOne_row_100 C a₂ a₃ a₄
  · exact spinOne_row_101 C a₂ a₃ a₄
  · exact spinOne_row_110 C a₂ a₃ a₄
  · exact spinOne_row_111 C a₂ a₃ a₄
  · exact spinOne_row_120 C a₂ a₃ a₄
  · exact spinOne_row_121 C a₂ a₃ a₄
  · exact spinOne_row_200 C a₂ a₃ a₄
  · exact spinOne_row_201 C a₂ a₃ a₄
  · exact spinOne_row_210 C a₂ a₃ a₄
  · exact spinOne_row_211 C a₂ a₃ a₄
  · exact spinOne_row_220 C a₂ a₃ a₄
  · exact spinOne_row_221 C a₂ a₃ a₄

private theorem spinZero_row_00 (C : Matrix (Fin 2) (Fin 2) ℂ) (a₂ a₃ a₄ : Fin 2) :
    let i := spinZeroIndex 0
    (∑ b : QubitWords, fourCopyAmp C ((0, a₂), (a₃, a₄)) b * (schurRows i (wordIndex b) : ℂ)) =
      ((C 0 0 * C 1 1 - C 0 1 * C 1 0) ^ 2) * (schurRows i (wordIndex ((0, a₂), (a₃, a₄))) : ℂ) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, fourCopyAmp]
  fin_cases a₂ <;> fin_cases a₃ <;> fin_cases a₄ <;>
    simp [schurRows, spinZeroIndex, wordIndex, finProdFinEquiv, Equiv.prodCongr] <;> ring
private theorem spinZero_row_01 (C : Matrix (Fin 2) (Fin 2) ℂ) (a₂ a₃ a₄ : Fin 2) :
    let i := spinZeroIndex 0
    (∑ b : QubitWords, fourCopyAmp C ((1, a₂), (a₃, a₄)) b * (schurRows i (wordIndex b) : ℂ)) =
      ((C 0 0 * C 1 1 - C 0 1 * C 1 0) ^ 2) * (schurRows i (wordIndex ((1, a₂), (a₃, a₄))) : ℂ) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, fourCopyAmp]
  fin_cases a₂ <;> fin_cases a₃ <;> fin_cases a₄ <;>
    simp [schurRows, spinZeroIndex, wordIndex, finProdFinEquiv, Equiv.prodCongr] <;> ring
private theorem spinZero_row_10 (C : Matrix (Fin 2) (Fin 2) ℂ) (a₂ a₃ a₄ : Fin 2) :
    let i := spinZeroIndex 1
    (∑ b : QubitWords, fourCopyAmp C ((0, a₂), (a₃, a₄)) b * (schurRows i (wordIndex b) : ℂ)) =
      ((C 0 0 * C 1 1 - C 0 1 * C 1 0) ^ 2) * (schurRows i (wordIndex ((0, a₂), (a₃, a₄))) : ℂ) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, fourCopyAmp]
  fin_cases a₂ <;> fin_cases a₃ <;> fin_cases a₄ <;>
    simp [schurRows, spinZeroIndex, wordIndex, finProdFinEquiv, Equiv.prodCongr] <;> ring
private theorem spinZero_row_11 (C : Matrix (Fin 2) (Fin 2) ℂ) (a₂ a₃ a₄ : Fin 2) :
    let i := spinZeroIndex 1
    (∑ b : QubitWords, fourCopyAmp C ((1, a₂), (a₃, a₄)) b * (schurRows i (wordIndex b) : ℂ)) =
      ((C 0 0 * C 1 1 - C 0 1 * C 1 0) ^ 2) * (schurRows i (wordIndex ((1, a₂), (a₃, a₄))) : ℂ) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, fourCopyAmp]
  fin_cases a₂ <;> fin_cases a₃ <;> fin_cases a₄ <;>
    simp [schurRows, spinZeroIndex, wordIndex, finProdFinEquiv, Equiv.prodCongr] <;> ring
/-- The two spin-zero columns carry the same squared determinant. -/
theorem spinZero_raw_action (C : Matrix (Fin 2) (Fin 2) ℂ)
    (k : Fin 2) (a : QubitWords) :
    let i := spinZeroIndex k
    (∑ b : QubitWords, fourCopyAmp C a b * (schurRows i (wordIndex b) : ℂ)) =
      ((C 0 0 * C 1 1 - C 0 1 * C 1 0) ^ 2) * (schurRows i (wordIndex a) : ℂ) := by
  rcases a with ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩⟩
  fin_cases k <;> fin_cases a₁
  · exact spinZero_row_00 C a₂ a₃ a₄
  · exact spinZero_row_01 C a₂ a₃ a₄
  · exact spinZero_row_10 C a₂ a₃ a₄
  · exact spinZero_row_11 C a₂ a₃ a₄

end FourCopy
