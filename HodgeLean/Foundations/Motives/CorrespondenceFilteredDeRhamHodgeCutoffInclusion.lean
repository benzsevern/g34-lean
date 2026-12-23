module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamHodgeCutoffIso
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamSheafToFullInt
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamSheafificationInclusion
public import HodgeLean.Foundations.Motives.CorrespondenceNaturalCutoffIntegerInclusion

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- The actual cutoff isomorphism respects the literal Hodge inclusion into the full de Rham complex. -/
theorem filteredHolomorphicDeRhamSheafComplexIntIsoHodge_inclusion
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] (p : ℕ) :
    (filteredHolomorphicDeRhamSheafComplexIntIsoHodge X p).hom ≫
      hodgeFilteredDeRhamInclusion X (p : ℤ) = filteredHolomorphicDeRhamSheafToFullInt X p := by
  change (HomologicalComplex.extendMap
      (filteredHolomorphicDeRhamSheafificationIso X (dim X.left) p).hom
        ComplexShape.embeddingUpNat ≫
      naturalCochainCutoffIntegerComparison (holomorphicDeRhamComplex X (dim X.left)) p) ≫
    HomologicalComplex.stupidTruncInclusion
      ((holomorphicDeRhamComplex X (dim X.left)).extend ComplexShape.embeddingUpNat)
        (ComplexShape.embeddingUpIntGE (p : ℤ)) = _
  rw [Category.assoc, naturalCochainCutoffIntegerComparison_inclusion,
    ← HomologicalComplex.extendMap_comp,
    ← filteredHolomorphicDeRhamSheafificationIso_inclusion X (dim X.left) p]
  rfl

end HodgeLean.Foundations.Motives
