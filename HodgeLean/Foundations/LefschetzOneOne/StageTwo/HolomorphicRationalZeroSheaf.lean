module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.HolomorphicZeroIntegerSquare
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegerInclusionFactorization

@[expose] public section

/-! The actual singular zero-cochain sheaf comparison retains the fixed integer inclusion. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology.Singular
open TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The actual holomorphic additive sheaf maps to the rational singular zero-cochain sheaf.
Source: Bredon, Sheaf Theory, second edition, III.1. -/
def holomorphicRationalZeroSheaf (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :
    holomorphicSheaf X ⟶ singularCochainSheaf ℚ (TopCat.of (ComplexPoint X)) 0 where
  hom := holomorphicRationalZeroPresheaf X ≫
    toSheafify (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
      (singularCochainPresheaf ℚ (TopCat.of (ComplexPoint X)) 0)

/-- The actual zero-cochain sheaf comparison commutes with the literal integral-to-rational augmentation.
Source: Bredon, Sheaf Theory, second edition, III.1; Voisin I, Theorem 11.30. -/
theorem integerInclusion_holomorphicZero_square (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :
    integerInclusion X ≫ holomorphicRationalZeroSheaf X =
      (TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).map
        (AddCommGrpCat.ofHom (Int.castAddHom ℚ)) ≫
          constantsToSingularCochainZeroSheaf ℚ (TopCat.of (ComplexPoint X)) := by
  let J := Opens.grothendieckTopology (TopCat.of (ComplexPoint X))
  let P := (Functor.const (Opens (TopCat.of (ComplexPoint X)))ᵒᵖ).obj (AddCommGrpCat.of ℤ)
  let c := (Functor.const (Opens (TopCat.of (ComplexPoint X)))ᵒᵖ).map
    (AddCommGrpCat.ofHom (Int.castAddHom ℚ)) ≫
      constantsToSingularCochainZero ℚ (TopCat.of (ComplexPoint X))
  change integerInclusion X ≫ holomorphicRationalZeroSheaf X =
    (presheafToSheaf J AddCommGrpCat).map _ ≫ (presheafToSheaf J AddCommGrpCat).map _
  rw [← Functor.map_comp]
  apply ((sheafificationAdjunction J AddCommGrpCat).homEquiv P _).injective
  change toSheafify J P ≫ (integerInclusion X ≫ holomorphicRationalZeroSheaf X).hom =
    toSheafify J P ≫ ((presheafToSheaf J AddCommGrpCat).map c).hom
  calc
    _ = (toSheafify J P ≫ (integerInclusion X).hom) ≫
        holomorphicRationalZeroPresheaf X ≫
          toSheafify J (singularCochainPresheaf ℚ (TopCat.of (ComplexPoint X)) 0) := by
      change toSheafify J P ≫ ((integerInclusion X).hom ≫
        (holomorphicRationalZeroPresheaf X ≫
          toSheafify J (singularCochainPresheaf ℚ (TopCat.of (ComplexPoint X)) 0))) = _
      simp only [Category.assoc]
    _ = (integerConstantPresheafMap X ≫ holomorphicRationalZeroPresheaf X) ≫
        toSheafify J (singularCochainPresheaf ℚ (TopCat.of (ComplexPoint X)) 0) := by
      rw [integerInclusion_factorization, Category.assoc]
    _ = c ≫ toSheafify J (singularCochainPresheaf ℚ (TopCat.of (ComplexPoint X)) 0) := by
      rw [integerConstant_holomorphicZero_square]
    _ = _ := toSheafify_naturality J c

#print axioms holomorphicRationalZeroSheaf
#print axioms integerInclusion_holomorphicZero_square
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
