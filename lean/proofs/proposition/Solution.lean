import Target
import UniversalUpper
import FourCopyProtocolScore
import SchurInstrument

theorem wishpool_solution : wishpool_target_prop := by
  let D := FourCopy.FiniteInstrument.schurData
  unfold wishpool_target_prop
  dsimp only
  refine ⟨3, -1, FourCopy.FiniteInstrument.kind D, FourCopy.FiniteInstrument.A D,
    FourCopy.FiniteInstrument.B D, FourCopy.FiniteInstrument.K D,
    FourCopy.FiniteInstrument.L D, ?_, ?_, ?_, ?_⟩
  · exact FourCopy.FiniteInstrument.schur_isInstrument
  · intro C _ h hh
    exact FourCopy.protocol_universal D rfl rfl rfl rfl C h hh
  · intro C hC
    exact FourCopy.protocol_probability D rfl rfl rfl rfl C hC
  · intro kind A B K L hInstrument hUniversal C hC
    obtain ⟨_, _, hPSD, _, _, _, hSuccess, hComplete⟩ := hInstrument
    have h := FourCopy.Upper.universal_upper kind A B K L hPSD hSuccess hComplete hUniversal C hC
    simpa only [FourCopy.Upper.outputAmp, FourCopy.Upper.inputAmp,
      Heca.FourCopy.weightProduct, sub_eq_add_neg, neg_one_mul] using h
