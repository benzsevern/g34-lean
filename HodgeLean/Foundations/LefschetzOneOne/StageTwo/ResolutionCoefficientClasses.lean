module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralRationalResolutionMap
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

@[expose] public section

/-! The literal coefficient map on injective representatives of fixed sheaf cohomology. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- The fixed integral-to-rational lift is a morphism of the actual resolutions. -/
def rationalResolutionHom (X : TopCat.{0}) :
    InjectiveResolution.Hom
      (TopCat.Sheaf.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℤ))
      (TopCat.Sheaf.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℚ))
      ((TopCat.Sheaf.constantFunctor X).map (AddCommGrpCat.ofHom (Int.castAddHom ℚ))) where
  hom := rationalResolutionMap X
  ι_f_zero_comp_hom_f_zero := by
    simpa only [HomologicalComplex.comp_f] using
      congrArg (fun k => k.f 0) (rationalResolutionMap_augmentation X)

/-- Fixed sheaf cohomology sends an integral representative to its literal
rational-resolution representative. -/
theorem coefficient_extMk (X : TopCat.{0}) (n : ℕ)
    (f : (TopCat.Sheaf.constantFunctor X).obj (AddCommGrpCat.of (ULift ℤ)) ⟶
      (TopCat.Sheaf.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℤ)).cocomplex.X n)
    (hf : f ≫ (TopCat.Sheaf.ambientConstantInjectiveResolution X
      (AddCommGrpCat.of ℤ)).cocomplex.d n (n + 1) = 0) :
    Sheaf.H.map
      ((TopCat.Sheaf.constantFunctor X).map (AddCommGrpCat.ofHom (Int.castAddHom ℚ))) n
      ((TopCat.Sheaf.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℤ)).extMk
        f (n + 1) rfl hf) =
    (TopCat.Sheaf.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℚ)).extMk
      (f ≫ (rationalResolutionMap X).f n) (n + 1) rfl
      (by rw [Category.assoc, HomologicalComplex.Hom.comm, ← Category.assoc, hf,
        zero_comp]) := by
  exact InjectiveResolution.extMk_comp_mk₀ f (n + 1) rfl hf (rationalResolutionHom X)

#print axioms rationalResolutionHom
#print axioms coefficient_extMk
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
