module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingularResolution
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingularAugmentationCoefficients

@[expose] public section

/-! Literal integer-to-rational maps on the fixed injective resolutions. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- The chosen resolution map lifts the literal integral-to-rational constant coefficient map. -/
def rationalResolutionMap (X : TopCat.{0}) :
    (TopCat.Sheaf.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℤ)).cocomplex ⟶
      (TopCat.Sheaf.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℚ)).cocomplex :=
  InjectiveResolution.desc
    ((TopCat.Sheaf.constantFunctor X).map (AddCommGrpCat.ofHom (Int.castAddHom ℚ)))
    (TopCat.Sheaf.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℚ))
    (TopCat.Sheaf.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℤ))

/-- The resolution map retains the literal coefficient augmentation.
Source: Bredon, Sheaf Theory, second edition, II.4. -/
theorem rationalResolutionMap_augmentation (X : TopCat.{0}) :
    (TopCat.Sheaf.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℤ)).ι ≫
      rationalResolutionMap X =
    (CochainComplex.single₀ (TopCat.Sheaf AddCommGrpCat X)).map
      ((TopCat.Sheaf.constantFunctor X).map (AddCommGrpCat.ofHom (Int.castAddHom ℚ))) ≫
      (TopCat.Sheaf.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℚ)).ι :=
  InjectiveResolution.desc_commutes _ _ _

#print axioms rationalResolutionMap_augmentation
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
