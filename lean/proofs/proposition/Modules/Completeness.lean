import Mathlib

open Matrix
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace FourCopy

/-- Apply both local success operators to an arbitrary input-amplitude matrix. -/
def outputOn {q : Type*} [Fintype q] (K L : Matrix (Fin 2) q ℂ)
    (Ξ : Matrix q q ℂ) (i j : Fin 2) : ℂ :=
  ∑ a : q, ∑ b : q, K i a * L j b * Ξ a b

private def asVector {q : Type*} (Ξ : Matrix q q ℂ) (r : q × q) : ℂ := Ξ r.1 r.2

private theorem normSq_vector {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    (star x ⬝ᵥ x).re = ∑ i, ‖x i‖^2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem terminal_gram_real {q : Type*} [Fintype q] (K L : Matrix (Fin 2) q ℂ)
    (Ξ : Matrix q q ℂ) :
    (star (asVector Ξ) ⬝ᵥ
      (((Kᴴ * K) ⊗ₖ (Lᴴ * L)) *ᵥ asVector Ξ)).re =
      ∑ i : Fin 2, ∑ j : Fin 2, ‖outputOn K L Ξ i j‖^2 := by
  let M := K ⊗ₖ L
  have hM (i j : Fin 2) : (M *ᵥ asVector Ξ) (i,j) = outputOn K L Ξ i j := by
    simp [M, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, asVector, outputOn]
  rw [Matrix.mul_kronecker_mul, ← Matrix.conjTranspose_kronecker]
  change (star (asVector Ξ) ⬝ᵥ ((Mᴴ * M) *ᵥ asVector Ξ)).re = _
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
    normSq_vector, Fintype.sum_prod_type]
  simp_rw [hM]

/-- The Born weight of a terminal history on an arbitrary input amplitude. -/
def terminalWeight {q : Type*} [Fintype q] (kind : List ℕ → Fin 4)
    (A B : List ℕ → Matrix q q ℂ) (Ξ : Matrix q q ℂ) (h : List ℕ) : ℝ :=
  if kind h = 2 ∨ kind h = 3 then
    (star (asVector Ξ) ⬝ᵥ ((A h ⊗ₖ B h) *ᵥ asVector Ξ)).re
  else 0

/-- Entrywise terminal completeness makes the terminal weights sum to the
input's squared Frobenius norm. -/
theorem terminal_hasSum {q : Type*} [Fintype q] [DecidableEq q]
    (kind : List ℕ → Fin 4) (A B : List ℕ → Matrix q q ℂ)
    (hcomplete : ∀ row column : q × q,
      HasSum (fun h : List ℕ =>
        if kind h = 2 ∨ kind h = 3 then A h row.1 column.1 * B h row.2 column.2 else 0)
        (if row = column then 1 else 0))
    (Ξ : Matrix q q ℂ) :
    HasSum (terminalWeight kind A B Ξ) (∑ a, ∑ b, ‖Ξ a b‖^2) := by
  let x := asVector Ξ
  let entry (h : List ℕ) (row col : q × q) : ℂ :=
    if kind h = 2 ∨ kind h = 3 then A h row.1 col.1 * B h row.2 col.2 else 0
  have hrow (row : q × q) :
      HasSum (fun h : List ℕ => ∑ col : q × q, star (x row) * entry h row col * x col)
        (∑ col : q × q, star (x row) * (if row = col then 1 else 0) * x col) :=
    hasSum_sum fun col _ => (((hcomplete row col).mul_left (star (x row))).mul_right (x col))
  have htotal :
      HasSum (fun h : List ℕ => ∑ row : q × q, ∑ col : q × q,
          star (x row) * entry h row col * x col)
        (∑ row : q × q, ∑ col : q × q, star (x row) * (if row = col then 1 else 0) * x col) :=
    hasSum_sum fun row _ => hrow row
  have hlimit :
      (∑ row : q × q, ∑ col : q × q, star (x row) * (if row = col then 1 else 0) * x col).re =
        ∑ a, ∑ b, ‖Ξ a b‖^2 := by
    have hsum (row : q × q) :
        (∑ col : q × q, star (x row) * (if row = col then 1 else 0) * x col) =
          star (x row) * x row := by
      simp [mul_ite, ite_mul]
    simp_rw [hsum]
    change (star x ⬝ᵥ x).re = _
    rw [normSq_vector, Fintype.sum_prod_type]
    rfl
  have hterm (h : List ℕ) :
      (∑ row : q × q, ∑ col : q × q, star (x row) * entry h row col * x col).re =
        terminalWeight kind A B Ξ h := by
    by_cases hh : kind h = 2 ∨ kind h = 3
    · rw [terminalWeight, ite_eq_left hh]
      congr 1
      simp only [entry, ite_eq_left hh, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
        mul_assoc]
      apply Finset.sum_congr rfl
      intro row _
      apply Finset.sum_congr rfl
      intro col _
      rcases row with ⟨i,j⟩
      rcases col with ⟨k,l⟩
      rw [Matrix.kronecker_apply, mul_assoc]
    · simp [entry, hh, terminalWeight]
  have hre := Complex.reCLM.hasSum htotal
  change HasSum (fun h => (∑ row : q × q, ∑ col : q × q,
      star (x row) * entry h row col * x col).re)
    ((∑ row : q × q, ∑ col : q × q, star (x row) * (if row = col then 1 else 0) * x col).re) at hre
  simpa only [hterm, hlimit] using hre

/-- The complete instrument bounds the sum of success output weights for
every matrix of input amplitudes, including arbitrary off-diagonal entries. -/
theorem success_output_tsum_le {q : Type*} [Fintype q] [DecidableEq q]
    (kind : List ℕ → Fin 4) (A B : List ℕ → Matrix q q ℂ)
    (K L : List ℕ → Matrix (Fin 2) q ℂ)
    (hPSD : ∀ h, (A h).PosSemidef ∧ (B h).PosSemidef)
    (hSuccess : ∀ h, kind h = 2 → A h = (K h)ᴴ * K h ∧ B h = (L h)ᴴ * L h)
    (hComplete : ∀ row column : q × q,
      HasSum (fun h : List ℕ =>
        if kind h = 2 ∨ kind h = 3 then A h row.1 column.1 * B h row.2 column.2 else 0)
        (if row = column then 1 else 0))
    (Ξ : Matrix q q ℂ) :
    (∑' h : List ℕ, if kind h = 2 then
        ∑ i : Fin 2, ∑ j : Fin 2, ‖outputOn (K h) (L h) Ξ i j‖^2 else 0) ≤
      ∑ a, ∑ b, ‖Ξ a b‖^2 := by
  let success (h : List ℕ) := if kind h = 2 then
    ∑ i : Fin 2, ∑ j : Fin 2, ‖outputOn (K h) (L h) Ξ i j‖^2 else 0
  have hnonneg (h : List ℕ) : 0 ≤ terminalWeight kind A B Ξ h := by
    unfold terminalWeight
    split_ifs with hh
    · exact Complex.nonneg_iff.mp
        (((hPSD h).1.kronecker (hPSD h).2).dotProduct_mulVec_nonneg (asVector Ξ)) |>.1
    · exact le_rfl
  have hle (h : List ℕ) : success h ≤ terminalWeight kind A B Ξ h := by
    by_cases hh : kind h = 2
    · obtain ⟨hA, hB⟩ := hSuccess h hh
      rw [show success h = _ from ite_eq_left hh, terminalWeight, ite_eq_left (Or.inl hh), hA, hB]
      exact (terminal_gram_real (K h) (L h) Ξ).ge
    · simpa only [success, ite_eq_right hh] using hnonneg h
  have hsnonneg (h : List ℕ) : 0 ≤ success h := by
    unfold success
    split_ifs
    · positivity
    · exact le_rfl
  have hsum := terminal_hasSum kind A B hComplete Ξ
  calc
    (∑' h : List ℕ, success h) ≤ ∑' h : List ℕ, terminalWeight kind A B Ξ h :=
      (Summable.of_nonneg_of_le hsnonneg hle hsum.summable).tsum_le_tsum hle hsum.summable
    _ = ∑ a, ∑ b, ‖Ξ a b‖^2 := hsum.tsum_eq

end FourCopy
