module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FunctionalOpenDifferential

@[expose] public section

/-! The literal global raw complex is the integral functional complex with its stated coefficients. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace Opposite
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- Top-open integral functionals with values in R identify with the actual raw R-cochains. -/
def functionalRawIso (R : Type) [CommRing R] (X : TopCat.{0}) :
    ((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat).mapHomologicalComplex (.up ℕ)).obj
      (functionalCochains (TopOpenSingularChainComplex ℤ X) (ModuleCat.of ℤ R)) ≅
    globalRawSingularCochainComplex R X :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (functionalOpenEquiv R X (op ⊤) n).toAddCommGrpIso) (by
      intro i j hij
      change i + 1 = j at hij
      subst j
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro φ
      change ((singularCochainPresheafComplex R X).d i (i + 1)).app (op ⊤)
        (functionalOpenEquiv R X (op ⊤) i φ) =
        functionalOpenEquiv R X (op ⊤) (i + 1)
          (φ.comp (((openSingularChainComplexFunctor ℤ X).obj ⊤).d (i + 1) i).hom)
      rw [singularCochainPresheafComplex_d]
      exact (functionalOpenEquiv_coboundary R X (op ⊤) i φ).symm)

#print axioms functionalRawIso
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
