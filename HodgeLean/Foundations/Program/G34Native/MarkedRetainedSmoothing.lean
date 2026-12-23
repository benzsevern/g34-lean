module

public import HodgeLean.Foundations.Program.G34Native.MarkedRetainedSmoothingProofs

/-! The powered Appendix A chart contains the degeneration and has a smooth
reference selecting the printed cover. The range consumer takes this chart and
selector together with its marking, period and frame inputs. -/

public section

namespace HodgeLean.Foundations.Program.G34Native

/-- The retained smoothing contains the degeneration and selects the printed cover at
its named smooth reference.
Source: G34 v1.5 §8.2, Lemma 8.3 and Appendix A (checked against source). -/
theorem retained_smoothing_at_degeneration :
    (0 : Fin 17 → ℂ) ∈ retainedSmoothingW ∧
      retainedSmoothingSelector retainedSmoothingReference = printedCoverBase :=
  MarkedRetainedSmoothingProofs.retained_smoothing_at_degeneration_aux

#print axioms retained_smoothing_at_degeneration

end HodgeLean.Foundations.Program.G34Native
