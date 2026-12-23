module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.HolomorphicRationalZeroCochains
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegerConstantPresheaf
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingularConstantValues

@[expose] public section

/-! Literal integer coefficients in the rational zero-cochain comparison of holomorphic sections. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology.Singular
open TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The pointwise holomorphic comparison retains the literal integral-to-rational constant map.
Source: Bredon, Sheaf Theory, second edition, III.1; Voisin I, Theorem 11.30. -/
theorem integerConstant_holomorphicZero_square (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :
    integerConstantPresheafMap X ≫ holomorphicRationalZeroPresheaf X =
      (Functor.const (Opens (TopCat.of (ComplexPoint X)))ᵒᵖ).map
        (AddCommGrpCat.ofHom (Int.castAddHom ℚ)) ≫
          constantsToSingularCochainZero ℚ (TopCat.of (ComplexPoint X)) := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro n
  change ℤ at n
  apply (singularCochainEquivSimplexFunction ℚ (TopCat.of (ComplexPoint X)) U 0).injective
  change singularCochainToSimplexFunction ℚ (TopCat.of (ComplexPoint X)) U 0
    (singularZeroCochainOfFunction ℚ (TopCat.of (ComplexPoint X)) U
      (fun _ => rationalComplexRetraction (n : ℂ))) =
    singularCochainToSimplexFunction ℚ (TopCat.of (ComplexPoint X)) U 0
      (constantSingularZeroCochain ℚ (TopCat.of (ComplexPoint X)) U (n : ℚ))
  rw [IntegralSingular.constantZero_simplex_value]
  change singularCochainToSimplexFunction ℚ (TopCat.of (ComplexPoint X)) U 0
    (singularCochainOfSimplexFunction ℚ (TopCat.of (ComplexPoint X)) U 0 _) = _
  rw [singularCochainToSimplexFunction_ofFunction]
  funext s
  change rationalComplexRetraction (n : ℂ) = (n : ℚ)
  simpa using rationalComplexRetraction_rat (n : ℚ)

#print axioms integerConstant_holomorphicZero_square
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
