module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamSheafComplexInt
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamSheafificationIso
public import HodgeLean.Foundations.Motives.CorrespondenceNaturalCutoffIntegerIsIso
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- The actual sheafified holomorphic cutoff identifies with the literal Hodge cutoff. -/
def filteredHolomorphicDeRhamSheafComplexIntIsoHodge
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] (p : ℕ) :
    filteredHolomorphicDeRhamSheafComplexInt X (dim X.left) p ≅
      hodgeFilteredDeRhamComplex X (p : ℤ) := by
  letI := naturalCochainCutoffIntegerComparison_isIso (holomorphicDeRhamComplex X (dim X.left)) p
  exact (ComplexShape.embeddingUpNat.extendFunctor
      (TopCat.Sheaf AddCommGrpCat (TopCat.of (ComplexPoint X)))).mapIso
        (filteredHolomorphicDeRhamSheafificationIso X (dim X.left) p) ≪≫
    asIso (naturalCochainCutoffIntegerComparison (holomorphicDeRhamComplex X (dim X.left)) p)

end HodgeLean.Foundations.Motives
