module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantComplexPullback
public import HodgeLean.Foundations.Library.Topology.RationalSheafComparisonNaturality

@[expose] public section

/-! # The actual integer-indexed singular-cochain complex pullback
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- Pullback of the actual rational singular-cochain sheaf complex, extended to integer degrees. -/
def singularComplexIntPullback {X Y : Over (Spec ↧ℂ)} (f : X ⟶ Y) :
    singularCochainSheafComplexInt Y ℚ ⟶
      ((TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.ofHom (Point.continuousMap f))).mapHomologicalComplex
        (.up ℤ)).obj (singularCochainSheafComplexInt X ℚ) := by
  let q := TopCat.ofHom (Point.continuousMap f)
  let P := TopCat.Sheaf.pushforward AddCommGrpCat q
  letI : P.Additive := Functor.additive_of_preserves_binary_products _
  exact extendMappedComplexHom P ComplexShape.embeddingUpNat
    (HodgeLean.Foundations.Program.singularCochainSheafComplexPullback ℚ q)

end HodgeLean.Foundations.Motives
