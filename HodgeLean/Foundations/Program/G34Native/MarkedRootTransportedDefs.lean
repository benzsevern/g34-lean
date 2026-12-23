module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedRootPlumbingDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingTransportedCovers
public import HodgeLean.Foundations.Program.G34Native.MarkedCoverEndpoint

/-! The transported compact fibres and their punctured configuration chart at
the Appendix A return exponents. -/

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

local notation "Slit" => marked_smoothing_domain
  (markedRootPlumbingChart markedRootPlumbingExponent)

/-- Positivity of the seventeen explicit coordinate powers.
Source: `markedRootPlumbingExponent` and its finite period table. -/
theorem marked_root_transported_exponent_pos : ∀ j, 0 < markedRootPlumbingExponent j := by
  decide

example : ∀ j, 0 < markedRootPlumbingExponent j := marked_root_transported_exponent_pos

/-- The compact covers with their transported marking at the published return powers.
Source: `markedPlumbingTransportedFamily` and `markedRootPlumbingExponent`. -/
def markedRootTransportedFamily : ↥Slit → GaloisCurveCover PrintedReflectionGroup 20 :=
  markedPlumbingTransportedFamily markedRootPlumbingExponent marked_root_transported_exponent_pos

example : ↥Slit → GaloisCurveCover PrintedReflectionGroup 20 := markedRootTransportedFamily

/-- The all-ones reference of the punctured configuration.
Source: `markedPlumbingSlitReference` and `marked_root_plumbing_one_mem`. -/
def markedRootTransportedReference : ↥Slit :=
  markedPlumbingSlitReference markedRootPlumbingExponent marked_root_transported_exponent_pos

example : markedRootTransportedReference =
    ⟨1, marked_root_plumbing_one_mem markedRootPlumbingExponent⟩ := rfl

/-- The chart carried by the transported marking for any positive exponent vector.
Source: `markedPlumbingTransportedFamily_marking`. -/
def markedPlumbingTransportedChart (e : Fin 17 → ℕ) (he : ∀ i, 0 < e i) :
    CoverConfigurationTrivialization (markedPlumbingTransportedFamily e he)
      (markedPlumbingSlitReference e he) :=
  (markedPlumbingTransportedFamily_marking e he).2.2.choose_spec.choose

example (e : Fin 17 → ℕ) (he : ∀ i, 0 < e i)
    (y : (markedPlumbingTransportedFamily e he
      (markedPlumbingSlitReference e he)).puncturedBase) :
    (markedPlumbingTransportedChart e he).move (markedPlumbingSlitReference e he) y = y :=
  (markedPlumbingTransportedChart e he).move_reference y

/-- The base chart carried by the transported marking on these fibres.
Source: `markedPlumbingTransportedFamily_marking`. -/
def markedRootTransportedChart :
    CoverConfigurationTrivialization markedRootTransportedFamily markedRootTransportedReference :=
  markedPlumbingTransportedChart markedRootPlumbingExponent marked_root_transported_exponent_pos

example : markedRootTransportedChart.move markedRootTransportedReference =
    Homeomorph.refl _ :=
  Homeomorph.ext markedRootTransportedChart.move_reference

end HodgeLean.Foundations.Program.G34Native
