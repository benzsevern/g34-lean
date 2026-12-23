module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingularQuasiIso
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.GlobalRestriction

@[expose] public section

/-! Ordinary integral cochains and global singular sheaf sections. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- Integral singular cochains map to their global sheafification.
Source: Bredon, Sheaf Theory, second edition, III.1. -/
def globalComparison (X : TopCat.{0}) :
    ((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex (.up ℕ)).obj
        (SingularCochainComplex ℤ X) ⟶ globalSingularCochainSheafComplex ℤ X :=
  ((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex (.up ℕ)).map
      (singularCochainComplexIsoTopOpen ℤ X).hom ≫
    (globalRawSingularCochainComplexIso ℤ X).inv ≫
      topOpenToGlobalSingularCochainSheafComplex ℤ X

/-- The integral comparison sends each cochain to its literal sheafification.
Source: Bredon, Sheaf Theory, second edition, III.1. -/
theorem globalComparison_apply (X : TopCat.{0}) (n : ℕ)
    (φ : Module.Dual ℤ ((SingularChainComplex ℤ X).X n)) :
    (globalComparison X).f n φ =
      (toSheafify (Opens.grothendieckTopology X) (singularCochainPresheaf ℤ X n)).app
        (Opposite.op ⊤) (φ.comp ((topOpenSingularChainComplexIso ℤ X).hom.f n).hom) := by
  simp only [globalComparison, HomologicalComplex.comp_f,
    topOpenToGlobalSingularCochainSheafComplex_f]
  rfl

#print axioms globalComparison_apply
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
