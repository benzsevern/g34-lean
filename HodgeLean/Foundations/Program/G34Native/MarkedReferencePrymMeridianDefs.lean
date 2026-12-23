module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymEndpoint
public import HodgeLean.Foundations.Program.G34Native.MarkedPhiSlitTransport

@[expose] public section

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped UpperHalfPlane

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymMeridian

open MarkedReferencePrymEndpoint (boundaryAnchor comparison MatchingMonodromy)

local notation "Data" => MarkedDiagonalIntegralData
  (markedRootPlumbingChart markedRootPlumbingExponent)
  (markedRootPlumbingSelector markedRootPlumbingExponent)
local notation "I" => (Fin 4 ⊕ Fin 4)

/-- Read the anchor fibre in the printed coordinates using the endpoint comparison.
Source: `MarkedDiagonalIntegralDataOf.compare`, `MarkedReferencePrymEndpoint.comparison`
and `markedReferencePrymRationalCoordinates`. -/
abbrev marking (D : Data) (h : MatchingMonodromy D) :
    D.variation.L.fiber (boundaryAnchor D) ≃ₗ[ℚ] (I → ParabolicK) :=
  ((D.compare (boundaryAnchor D) D.reference_pos).trans (comparison D h)).trans
    markedReferencePrymRationalCoordinates

example (D : Data) (h : MatchingMonodromy D) :
    marking D h 0 = 0 := map_zero _

#print axioms marking

end HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymMeridian
