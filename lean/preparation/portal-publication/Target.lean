import Mathlib

open scoped BigOperators Matrix ComplexOrder

def wishpool_target_prop : Prop :=
  let Q := (Fin 2 × Fin 2) × (Fin 2 × Fin 2)
  let Input := Matrix (Fin 2) (Fin 2) ℂ
  let History := List ℕ
  let NodeKinds := History → Fin 4
  let LocalEffects := History → Matrix Q Q ℂ
  let LocalKraus := History → Matrix (Fin 2) Q ℂ
  let normalized (C : Input) : Prop := (∑ i : Fin 2, ∑ j : Fin 2, ‖C i j‖ ^ 2) = 1
  let inputAmp (C : Input) (a b : Q) : ℂ :=
    C a.1.1 b.1.1 * C a.1.2 b.1.2 * C a.2.1 b.2.1 * C a.2.2 b.2.2
  let outputAmp (K L : Matrix (Fin 2) Q ℂ) (C : Input) (i j : Fin 2) : ℂ :=
    ∑ a : Q, ∑ b : Q, K i a * L j b * inputAmp C a b
  let child (h : History) (outcome : ℕ) : History := h ++ [outcome]
  let terminal (kind : NodeKinds) (h : History) : Prop := kind h = 2 ∨ kind h = 3
  -- The node kinds are Alice steps, Bob steps, success leaves and failure leaves.
  -- Local effects are computed from the original input space along each history.
  let isInstrument (kind : NodeKinds) (A B : LocalEffects) (K L : LocalKraus) : Prop :=
    A [] = 1 ∧ B [] = 1 ∧
    (∀ h, (A h).PosSemidef ∧ (B h).PosSemidef) ∧
    (∀ h, kind h = 0 →
      (∀ outcome, B (child h outcome) = B h) ∧
      (∀ i j : Q, HasSum (fun outcome => A (child h outcome) i j) (A h i j))) ∧
    (∀ h, kind h = 1 →
      (∀ outcome, A (child h outcome) = A h) ∧
      (∀ i j : Q, HasSum (fun outcome => B (child h outcome) i j) (B h i j))) ∧
    (∀ h, terminal kind h → ∀ outcome, A (child h outcome) = 0 ∧ B (child h outcome) = 0) ∧
    (∀ h, kind h = 2 → A h = (K h).conjTranspose * K h ∧ B h = (L h).conjTranspose * L h) ∧
    (∀ row column : Q × Q,
      HasSum (fun h : History =>
        if kind h = 2 ∨ kind h = 3 then A h row.1 column.1 * B h row.2 column.2 else 0)
        (if row = column then 1 else 0))
  let isUniversal (kind : NodeKinds) (K L : LocalKraus) : Prop :=
    ∀ C : Input, normalized C → ∀ h, kind h = 2 →
      outputAmp (K h) (L h) C 0 1 = 0 ∧
      outputAmp (K h) (L h) C 1 0 = 0 ∧
      outputAmp (K h) (L h) C 0 0 = outputAmp (K h) (L h) C 1 1
  let probability (kind : NodeKinds) (K L : LocalKraus) (C : Input) : ℝ :=
    tsum (fun h : History =>
      if kind h = 2 then ∑ i : Fin 2, ∑ j : Fin 2, ‖outputAmp (K h) (L h) C i j‖ ^ 2
      else 0)
  let weightProduct (C : Input) : ℝ := ‖C 0 0 * C 1 1 - C 0 1 * C 1 0‖ ^ 2
  let value (linear quadratic : ℝ) (C : Input) : ℝ :=
    linear * weightProduct C + quadratic * (weightProduct C) ^ 2
  ∃ (linear quadratic : ℝ) (kind : NodeKinds) (A B : LocalEffects) (K L : LocalKraus),
    isInstrument kind A B K L ∧ isUniversal kind K L ∧
    (∀ C : Input, normalized C → probability kind K L C = value linear quadratic C) ∧
    (∀ (otherKind : NodeKinds) (otherA otherB : LocalEffects) (otherK otherL : LocalKraus),
      isInstrument otherKind otherA otherB otherK otherL →
      isUniversal otherKind otherK otherL →
      ∀ C : Input, normalized C → probability otherKind otherK otherL C ≤ value linear quadratic C)
