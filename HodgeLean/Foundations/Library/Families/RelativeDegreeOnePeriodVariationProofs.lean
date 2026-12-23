module

public import HodgeLean.Foundations.Library.Families.RelativeDegreeOnePeriodCoordinates
import HodgeLean.Foundations.Library.Families.RelativeTorusExponential
import HodgeLean.Foundations.Library.Families.RelativeTorusExponentialComparison

/-! # Holomorphic variation of the marked degree-one period matrix
-/

@[expose] public section

namespace HodgeLean.Foundations.Library.Families.RelativeDegreeOnePeriodCoordinates

set_option maxRecDepth 2048 in
theorem relTorus_degreeOne_hasLocalPeriodCoordinates_aux :
    relTorus_degreeOne_hasLocalPeriodCoordinates_target := by
  intro E B _ _ _ _ _ _ _ _ M _ _ _ A q hq X _ φ ⟨Φ, hΦ⟩ hP b₀
  obtain ⟨U, hU, hb₀, r, ⟨D⟩⟩ := RelativeTorusExponential.relTorus_exists_localExponential M A q hq hP b₀
  exact RelativeTorusExponential.periodCoordinatesAt_of_localExponential
    (E := E) (B := B) (M := M) (X := X) A q hP φ Φ hΦ (centre := ⟨b₀, hb₀⟩) (r := r) hU D

#print axioms relTorus_degreeOne_hasLocalPeriodCoordinates_aux

end HodgeLean.Foundations.Library.Families.RelativeDegreeOnePeriodCoordinates
