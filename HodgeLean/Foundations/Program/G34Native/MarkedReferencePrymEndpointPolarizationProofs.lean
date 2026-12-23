module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymEndpointDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymEndpointDegree
public import HodgeLean.Foundations.Program.G34Native.SurfaceCapDuality

/-! Proof of FM-5a: the compact endpoint lift preserves the curve
intersection forms on periods. -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymEndpointPolarizationProofs

open MarkedReferencePrymEndpoint (index MatchingMonodromy endpointLift)

local notation "e" => markedRootPlumbingExponent
local notation "Geo" => markedPrintedGeometricPrymFamily
local notation "C₀" => (GeometricPrymFamily.cover Geo printedCoverBase)
local notation "Data" => MarkedDiagonalIntegralData (markedRootPlumbingChart e) (markedRootPlumbingSelector e)

set_option maxHeartbeats 400000 in
/-- Degree `+1`: the period marking of the compact endpoint lift carries the
printed curve's intersection form to that of the selected curve. -/
theorem endpointLift_intersection_aux (D : Data) (h : MatchingMonodromy D)
    (x y : b3_periodLattice ℂ (C₀).C) :
    ((Geo).factor (index D)).intersection
        (retainedCoverPeriodMark (endpointLift D h).val x)
        (retainedCoverPeriodMark (endpointLift D h).val y) =
      ((Geo).factor printedCoverBase).intersection x y := by
  have hdual := fun (wD : Homology ℤ (TopCat.of ((Geo).cover (index D)).C) 2)
      (hwD : ∀ z : ((Geo).cover (index D)).C,
        (relativeHomologyProjection ℤ (pointComplementPair z) 2).hom wD =
          b6m_surfaceLocalClass ℤ z) =>
    surface_cap_surjective_of_fundamentalClass wD hwD
  have key := MarkedReferencePrymEndpoint.endpointLift_intersection_of_poincareDuality D h hdual x y
  exact key

end HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymEndpointPolarizationProofs
