module

public import HodgeLean.Foundations.Program.G34Native.MarkedRootPlumbing

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The powered Appendix A neighbourhood used for the retained smoothing.
Source: G34 v1.5 §8.2, Lemma 8.3 and Appendix A (checked against source). -/
abbrev retainedSmoothingW : TopologicalSpace.Opens (Fin 17 → ℂ) :=
  markedRootPlumbingChart markedRootPlumbingExponent

/-- The all-ones smooth reference on the positive slit.
Source: G34 v1.5 §8.2, Lemma 8.3 and Appendix A (checked against source). -/
abbrev retainedSmoothingReference : marked_smoothing_domain retainedSmoothingW :=
  markedPlumbingBaseReference markedRootPlumbingExponent

/-- The printed cover selector on the retained smoothing slit.
Source: G34 v1.5 §8.2, Lemma 8.3 and Appendix A (checked against source). -/
abbrev retainedSmoothingSelector :
    marked_smoothing_domain retainedSmoothingW → PrintedCoverIndex :=
  markedRootPlumbingSelector markedRootPlumbingExponent

example : retainedSmoothingReference.val = (1 : Fin 17 → ℂ) := rfl

end HodgeLean.Foundations.Program.G34Native
