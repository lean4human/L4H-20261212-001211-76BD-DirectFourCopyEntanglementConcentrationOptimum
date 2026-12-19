import Mathlib

open scoped BigOperators Matrix

namespace FourCopy.Upper

abbrev Q := (Fin 2 × Fin 2) × (Fin 2 × Fin 2)
abbrev Input := Matrix (Fin 2) (Fin 2) ℂ
abbrev Kraus := Matrix (Fin 2) Q ℂ

def inputAmp (C : Input) (a b : Q) : ℂ :=
  C a.1.1 b.1.1 * C a.1.2 b.1.2 * C a.2.1 b.2.1 * C a.2.2 b.2.2

def outputAmp (K L : Kraus) (C : Input) (i j : Fin 2) : ℂ :=
  ∑ a : Q, ∑ b : Q, K i a * L j b * inputAmp C a b

def normalized (C : Input) : Prop :=
  (∑ i : Fin 2, ∑ j : Fin 2, ‖C i j‖ ^ 2) = 1

def bellOutput (K L : Kraus) (C : Input) : Prop :=
  outputAmp K L C 0 1 = 0 ∧ outputAmp K L C 1 0 = 0 ∧
    outputAmp K L C 0 0 = outputAmp K L C 1 1

def weight (a : Q) : ℕ := a.1.1.val + a.1.2.val + a.2.1.val + a.2.2.val

def coherentInput (z w : ℂ) : Input := Matrix.of fun i j => z ^ i.val * w ^ j.val

def coherentRow (K : Kraus) (i : Fin 2) (z : ℂ) : ℂ :=
  ∑ a : Q, K i a * z ^ weight a

theorem outputAmp_smul (K L : Kraus) (C : Input) (t : ℂ) (i j : Fin 2) :
    outputAmp K L (t • C) i j = t^4 * outputAmp K L C i j := by
  simp only [outputAmp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [inputAmp, Matrix.smul_apply, smul_eq_mul]
  ring

theorem outputAmp_coherent (K L : Kraus) (z w : ℂ) (i j : Fin 2) :
    outputAmp K L (coherentInput z w) i j = coherentRow K i z * coherentRow L j w := by
  simp only [outputAmp, coherentRow, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [inputAmp, coherentInput, Matrix.of_apply, weight, pow_add]
  ring

private theorem coherent_normalizing_scale (z w : ℂ) :
    ∃ t : ℂ, t ≠ 0 ∧ normalized (t • coherentInput z w) := by
  let C := coherentInput z w
  let s := ∑ i : Fin 2, ∑ j : Fin 2, ‖C i j‖ ^ 2
  have hC : C 0 0 = 1 := by simp [C, coherentInput]
  have hs : 0 < s := by
    have h : (1 : ℝ) ≤ s := by
      calc
        1 = ‖C 0 0‖ ^ 2 := by simp [hC]
        _ ≤ ∑ j : Fin 2, ‖C 0 j‖ ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg ‖C 0 j‖) (Finset.mem_univ 0)
        _ ≤ s :=
          Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg ‖C i j‖))
            (Finset.mem_univ 0)
    linarith
  let t : ℂ := ((√s)⁻¹ : ℝ)
  have htReal : 0 < (√s)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hs)
  refine ⟨t, by dsimp [t]; exact_mod_cast htReal.ne', ?_⟩
  have hnorm : ‖t‖ = (√s)⁻¹ := by
    simp only [t, Complex.norm_real, Real.norm_of_nonneg htReal.le]
  have hj : ‖t‖^2 * s = 1 := by
    rw [hnorm, inv_pow, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne']
  simpa only [normalized, Matrix.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum, C, s] using hj

/-- A normalized-input Bell condition extends to each unnormalized coherent input. -/
theorem bellOutput_coherent (K L : Kraus)
    (huniv : ∀ C : Input, normalized C → bellOutput K L C) (z w : ℂ) :
    bellOutput K L (coherentInput z w) := by
  obtain ⟨t, ht, hC⟩ := coherent_normalizing_scale z w
  have h := huniv _ hC
  simp only [bellOutput, outputAmp_smul] at h
  rw [bellOutput]
  exact ⟨(mul_eq_zero.mp h.1).resolve_left (pow_ne_zero _ ht),
    (mul_eq_zero.mp h.2.1).resolve_left (pow_ne_zero _ ht),
    mul_left_cancel₀ (pow_ne_zero _ ht) h.2.2⟩

private theorem product_bell_zero (a b c d : ℂ) (had : a*d=0) (hbc : b*c=0)
    (hab : a*c=b*d) : a*c=0 ∧ a*d=0 ∧ b*c=0 ∧ b*d=0 := by
  have hac : a*c = 0 := by
    have hs : (a*c)^2 = 0 := by
      calc
        (a*c)^2 = (a*c)*(b*d) := by simpa only [pow_two] using congrArg ((a*c)*·) hab
        _ = (a*d)*(b*c) := by ring
        _ = 0 := by rw [had, zero_mul]
    exact (mul_self_eq_zero.mp (by simpa only [pow_two] using hs))
  exact ⟨hac, had, hbc, hab.symm.trans hac⟩

/-- Each successful leaf kills one side's entire coherent family. -/
theorem left_or_right_coherent_killed (K L : Kraus)
    (huniv : ∀ C : Input, normalized C → bellOutput K L C) :
    (∀ (i : Fin 2) (z : ℂ), coherentRow K i z = 0) ∨
      (∀ (j : Fin 2) (w : ℂ), coherentRow L j w = 0) := by
  have hzero (i j : Fin 2) (z w : ℂ) : coherentRow K i z * coherentRow L j w = 0 := by
    have h := bellOutput_coherent K L huniv z w
    simp only [bellOutput, outputAmp_coherent] at h
    have hh := product_bell_zero (coherentRow K 0 z) (coherentRow K 1 z)
      (coherentRow L 0 w) (coherentRow L 1 w) h.1 h.2.1 h.2.2
    fin_cases i <;> fin_cases j
    · exact hh.1
    · exact hh.2.1
    · exact hh.2.2.1
    · exact hh.2.2.2
  by_cases hk : ∀ (i : Fin 2) (z : ℂ), coherentRow K i z = 0
  · exact Or.inl hk
  · push Not at hk
    obtain ⟨i, z, hi⟩ := hk
    exact Or.inr (fun j w => (mul_eq_zero.mp (hzero i j z w)).resolve_left hi)

end FourCopy.Upper
