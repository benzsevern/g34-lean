module

public import HodgeLean.Foundations.Program.G34Native.MarkedPhiSlitTransport
public import HodgeLean.Foundations.Program.G34Native.MarkedRootPlumbingDefs

/-! The based braid on the powered Appendix A reference torus. -/

@[expose] public section

noncomputable section
open scoped UpperHalfPlane
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

/-- Follow the labelled branch configuration after the signed, powered phase map.
Source: G34 v1.5, §8.1, Lemma 8.2 and Appendix A (checked against source). -/
def markedRootPlumbingBraid (z₀ : Fin 17 → ℍ) (rev : Bool) :
    FundamentalGroup (boundary_punctured 17) (boundary_cover 17 z₀) →*
      FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint) :=
  markedPhiReferenceTorusBraid z₀ markedRootPlumbingExponent rev

example : markedRootPlumbingBraid (fun _ ↦ UpperHalfPlane.I) false 1 = 1 :=
  map_one _

#print axioms markedRootPlumbingBraid

end HodgeLean.Foundations.Program.G34Native
