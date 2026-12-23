module

public import HodgeLean.Foundations.LefschetzOneOne.GagaFrameSection
public import HodgeLean.Foundations.LefschetzOneOne.GagaLocalSectionGenerator
public import Mathlib.LinearAlgebra.Finsupp.Pi

@[expose] public section

/-! # Open-generator maps selected by actual local frames -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace HodgeLean.Foundations.LefschetzOneOne
universe u
variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
    {M : SheafOfModules.{u} R} {U : Opens T}

/-- The representable generator map of a frame is invertible on every subordinate section module. -/
theorem frameGeneratorPresheafComponent_isIso
    (e : M.over U ≅ SheafOfModules.unit (R.over U)) (V : Opens T) (hV : V ≤ U) :
    IsIso ((openSectionGeneratorPresheafMap M U (localFrameSection e)).app (op V)) := by
  classical
  letI : Subsingleton ((yoneda.obj U).obj (op V)) := inferInstanceAs (Subsingleton (V ⟶ U))
  let E : ((PresheafOfModules.free R.obj).obj (yoneda.obj U)).obj (op V) ≃ₗ[R.obj.obj (op V)]
      M.val.obj (op V) :=
    Finsupp.uniqueLinearEquiv (R.obj.obj (op V)) (R.obj.obj (op V)) (homOfLE hV) ≪≫ₗ
      (localSheafFrameCoordinate e V hV).symm
  have he : (openSectionGeneratorPresheafMap M U (localFrameSection e)).app (op V) =
      ConcreteCategory.ofHom (C := ModuleCat (R.obj.obj (op V))) E.toLinearMap := by
    apply ModuleCat.free_hom_ext
    intro i
    have hi : i = homOfLE hV := Subsingleton.elim _ _
    subst i
    apply (localSheafFrameCoordinate e V hV).injective
    calc
      _ = (1 : R.obj.obj (op V)) :=
        (congrArg (localSheafFrameCoordinate e V hV)
          (openSectionGeneratorPresheafMap_freeMk M U V hV (localFrameSection e))).trans
            (localFrameSection_restrict e V hV)
      _ = _ := by
        change (1 : R.obj.obj (op V)) = localSheafFrameCoordinate e V hV
          ((localSheafFrameCoordinate e V hV).symm
            ((Finsupp.single (homOfLE hV) (1 : R.obj.obj (op V))) (homOfLE hV)))
        rw [LinearEquiv.apply_symm_apply, Finsupp.single_eq_same]

  rw [he]
  exact (ConcreteCategory.isIso_iff_bijective _).mpr E.bijective

/-- The actual global map selected by a local frame is invertible on that open subsite. -/
theorem frameGeneratorMap_over_isIso (e : M.over U ≅ SheafOfModules.unit (R.over U)) :
    IsIso ((openSectionGeneratorMap M U (localFrameSection e)).over U) := by
  let f := openSectionGeneratorPresheafMap M U (localFrameSection e)
  letI (W : (Over U)ᵒᵖ) : IsIso (((overAdditivePresheafFunctor R U).map f).app W) := by
    let V := W.unop.left
    letI := frameGeneratorPresheafComponent_isIso e V (leOfHom W.unop.hom)
    exact inferInstanceAs (IsIso ((forget₂ (ModuleCat (R.obj.obj (op V))) AddCommGrpCat).map
      (f.app (op V))))
  letI : IsIso ((overAdditivePresheafFunctor R U).map f) := NatIso.isIso_of_isIso_app _
  exact openSectionGeneratorMap_over_isIso M U (localFrameSection e)

#print axioms frameGeneratorMap_over_isIso
#print axioms frameGeneratorPresheafComponent_isIso
end HodgeLean.Foundations.LefschetzOneOne
