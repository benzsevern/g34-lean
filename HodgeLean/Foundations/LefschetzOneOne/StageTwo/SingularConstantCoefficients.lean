module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingularConstantValues

@[expose] public section

/-! Constant singular cochains retain literal coefficient maps. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace Opposite
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- The raw constant-cochain augmentation commutes with the literal coefficient homomorphism.
Source: Bredon, Sheaf Theory, second edition, III.1. -/
theorem constantPresheaf_coefficient_square {R S : Type} [CommRing R] [CommRing S]
    (f : R →+ S) (X : TopCat.{0}) :
    (Functor.const (Opens X)ᵒᵖ).map (AddCommGrpCat.ofHom f) ≫ constantsToSingularCochainZero S X =
      constantsToSingularCochainZero R X ≫ presheafCoefficients f X 0 := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro r
  change R at r
  apply (singularCochainEquivSimplexFunction S X U 0).injective
  change singularCochainToSimplexFunction S X U 0 (constantSingularZeroCochain S X U (f r)) =
    singularCochainToSimplexFunction S X U 0
      (simplexFunctionCoefficients f X U 0 (constantSingularZeroCochain R X U r))
  rw [simplexFunctionCoefficients_eval, constantZero_simplex_value, constantZero_simplex_value]

#print axioms constantPresheaf_coefficient_square
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
