module

public import HodgeLean.Foundations.Library.Families.RelativeDegreeOneFramesDefs
import HodgeLean.Foundations.Library.Families.RelativeDegreeOnePeriodVariation

/-! # The relative degree-one frame target
-/

@[expose] public section

namespace HodgeLean.Foundations.Library.Families.RelativeDegreeOneFrames

/-- Local holomorphic frames in the given product marking of the relative family.
Source: Griffiths, *Periods of Integrals on Algebraic Manifolds II* (1968), §1(a), Thm. 1.1
(checked against source). -/
theorem relTorus_degreeOne_hasLocalFrames_aux : relTorus_degreeOne_hasLocalFrames_target := by
  intro E B _ _ _ _ _ _ _ _ M _ _ _ A q hq X _ φ hΦ hP
  exact RelativeDegreeOnePeriodCoordinates.localFrames_of_periodCoordinates E A q φ hP
    (RelativeDegreeOnePeriodCoordinates.relTorus_degreeOne_hasLocalPeriodCoordinates
      M A q hq X φ hΦ hP)

#print axioms relTorus_degreeOne_hasLocalFrames_aux

end HodgeLean.Foundations.Library.Families.RelativeDegreeOneFrames
