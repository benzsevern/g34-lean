module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegerConstantLocalInjectivity
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegerInclusionFactorization
public import Mathlib.CategoryTheory.Sites.LocallyBijective

@[expose] public section

/-! The actual monomorphism in the fixed normalized analytic exponential sequence. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Literal constant integer local injectivity makes the fixed integral inclusion a monomorphism.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I, Theorem 11.30. -/
theorem integerInclusion_mono (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] : Mono (integerInclusion X) := by
  let J := Opens.grothendieckTopology (TopCat.of (ComplexPoint X))
  let P := (Functor.const (Opens (TopCat.of (ComplexPoint X)))ᵒᵖ).obj (AddCommGrpCat.of ℤ)
  letI : CategoryTheory.Presheaf.IsLocallyInjective J (integerConstantPresheafMap X) :=
    integerConstantPresheaf_locallyInjective X
  have hcomp : CategoryTheory.Presheaf.IsLocallyInjective J
      (toSheafify J P ≫ (integerInclusion X).hom) := by
    rw [integerInclusion_factorization]
    infer_instance
  letI : CategoryTheory.Sheaf.IsLocallyInjective (integerInclusion X) :=
    (CategoryTheory.Presheaf.comp_isLocallyInjective_iff J
      (toSheafify J P) (integerInclusion X).hom).mp hcomp
  exact CategoryTheory.Sheaf.mono_of_isLocallyInjective (integerInclusion X)

#print axioms integerInclusion_mono
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
