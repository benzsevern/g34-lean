module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamHodgeCutoffIso

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives

/-- The actual sheafified cutoff and the literal Hodge cutoff have equivalent hypercohomology groups. -/
def filteredHolomorphicDeRhamHodgeHypercohomologyEquiv
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] (p : ℕ) (n : ℤ) :
    ℍ^n(X; filteredHolomorphicDeRhamSheafComplexInt X (TopologicalSpace.dim X.left) p) ≃
      ℍ^n(X; hodgeFilteredDeRhamComplex X (p : ℤ)) :=
  Localization.SmallShiftedHom.postcompEquiv (filteredHolomorphicDeRhamSheafComplexIntIsoHodge X p).hom
    (by change QuasiIso (filteredHolomorphicDeRhamSheafComplexIntIsoHodge X p).hom; infer_instance)

end HodgeLean.Foundations.Motives
