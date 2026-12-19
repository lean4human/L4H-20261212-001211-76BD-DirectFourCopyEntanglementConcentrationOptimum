import FourCopySuccess
import Protocol

namespace FourCopy

open FiniteInstrument

/-- The amplitude condition for the concrete success maps, over every input. -/
theorem protocol_universal (D : Data)
    (hKOne : D.KOne = KOne) (hLOne : D.LOne = LOne)
    (hKTwo : D.KTwo = KTwo) (hLTwo : D.LTwo = LTwo)
    (C : Input) (h : History) (hh : kind D h = 2) :
    outputAmp (K D h) (L D h) C 0 1 = 0 ∧
      outputAmp (K D h) (L D h) C 1 0 = 0 ∧
      outputAmp (K D h) (L D h) C 0 0 = outputAmp (K D h) (L D h) C 1 1 := by
  rcases (kind_eq_success D h).mp hh with ⟨r, l, p, rfl⟩ | rfl
  · simp [hKOne, hLOne, spinOne_output]
  · simp [hKTwo, hLTwo, spinZero_output]

/-- Evaluating the success-history sum with the exact frozen probability weights. -/
theorem protocol_probability (D : Data)
    (hKOne : D.KOne = KOne) (hLOne : D.LOne = LOne)
    (hKTwo : D.KTwo = KTwo) (hLTwo : D.LTwo = LTwo)
    (C : Input) (hC : normalized C) :
    (∑' h : History, if kind D h = 2 then successWeight (K D h) (L D h) C else 0) =
      3 * ‖determinant C‖ ^ 2 + (-1) * (‖determinant C‖ ^ 2) ^ 2 := by
  rw [successTsum]
  simpa only [K_successOne, L_successOne, K_successTwo, L_successTwo,
    hKOne, hLOne, hKTwo, hLTwo, Complex.normSq_eq_norm_sq, sub_eq_add_neg,
    neg_one_mul] using successWeights_total C hC

end FourCopy
