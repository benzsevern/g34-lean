module

public import HodgeLean.Foundations.Motives.CorrespondenceComponentSupportFibreEquiv
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion

@[expose] public section

/-! # Actual topological component coordinates on the original analytic support -/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint Topology
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original closed component inclusion identifies its actual complex
points homeomorphically with the original ambient analytic support.
Source: Hartshorne, Algebraic Geometry, II.3; closed-immersion analytification. -/
def componentPointSupportHomeomorph
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (w : X.left) : ComplexPoint (a2r_component X w) ≃ₜ cycleComponentSupport X w := by
  let i : a2r_component X w ⟶ X := Over.homMk (cycleComponentι X.left w) rfl
  letI : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion (cycleComponentι X.left w))
  have he : IsClosedEmbedding (cycleComponentMap X w) := isClosedEmbedding_map_of_closedImmersion i
  exact he.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (range_cycleComponentMap X w))

end HodgeLean.Foundations.Motives
