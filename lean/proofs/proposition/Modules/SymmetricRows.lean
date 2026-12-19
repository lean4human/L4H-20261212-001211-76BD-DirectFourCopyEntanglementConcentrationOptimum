import Coherent

open scoped BigOperators Matrix

namespace FourCopy.Upper

def weightIndex (a : Q) : Fin 5 := ⟨weight a, by
  have h₁ := a.1.1.isLt
  have h₂ := a.1.2.isLt
  have h₃ := a.2.1.isLt
  have h₄ := a.2.2.isLt
  unfold weight
  omega⟩

def weightRow (K : Kraus) (i : Fin 2) (n : Fin 5) : ℂ :=
  ∑ a : Q, if weightIndex a = n then K i a else 0

theorem coherentRow_eq_weightRow (K : Kraus) (i : Fin 2) (z : ℂ) :
    coherentRow K i z = ∑ n : Fin 5, weightRow K i n * z ^ n.val := by
  simp only [weightRow, Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold coherentRow
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single_of_mem (weightIndex a) (Finset.mem_univ _)]
  · simp [weightIndex]
  · intro n _ hn
    simp [hn.symm]

private theorem degreeFour_coefficients_zero (c : Fin 5 → ℂ)
    (h : ∀ z : ℂ, (∑ n : Fin 5, c n * z ^ n.val) = 0) :
    ∀ n, c n = 0 := by
  have h0 := h 0
  have h1 := h 1
  have hn1 := h (-1)
  have h2 := h 2
  have hn2 := h (-2)
  norm_num [Fin.sum_univ_succ] at h0 h1 hn1 h2 hn2
  intro n
  fin_cases n
  · exact h0
  · change c 1 = 0
    linear_combination (8*h1-8*hn1-h2+hn2)/12
  · change c 2 = 0
    linear_combination (16*h1+16*hn1-h2-hn2-30*h0)/24
  · change c 3 = 0
    linear_combination (h2-hn2-2*h1+2*hn1)/12
  · change c 4 = 0
    linear_combination (h2+hn2-4*h1-4*hn1+6*h0)/24

/-- A row that kills every coherent tensor kills the equal-weight sums of
computational basis states in every Hamming-weight subspace. -/
theorem weightRows_zero_of_coherentRows_zero (K : Kraus)
    (h : ∀ (i : Fin 2) (z : ℂ), coherentRow K i z = 0) :
    ∀ i n, weightRow K i n = 0 := by
  intro i
  apply degreeFour_coefficients_zero
  intro z
  rw [← coherentRow_eq_weightRow]
  exact h i z

theorem bellOutput_weightRows_zero (K L : Kraus)
    (huniv : ∀ C : Input, normalized C → bellOutput K L C) :
    (∀ i n, weightRow K i n = 0) ∨ (∀ j n, weightRow L j n = 0) := by
  exact (left_or_right_coherent_killed K L huniv).imp
    (weightRows_zero_of_coherentRows_zero K) (weightRows_zero_of_coherentRows_zero L)

end FourCopy.Upper
