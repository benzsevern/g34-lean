module

public import HodgeLean.Foundations.Program.G32Native.PairedConormalPointCoordinatesProjection
public import HodgeLean.Foundations.Library.BundleThom.ConormalFrameCoefficientHelpers
public import HodgeLean.Foundations.Library.BundleThom.ConormalFrameRestrictionHelpers
public import HodgeLean.Foundations.Library.BundleThom.ConormalSectionAlgebraHelpers
public import HodgeLean.Foundations.Library.BundleThom.DualCoordinateEvaluationHelpers
public import HodgeLean.Foundations.Library.BundleThom.FreePointProjectionHelpers
public import HodgeLean.Foundations.Library.BundleThom.FreeSectionSpecializationHelpers
public import HodgeLean.Foundations.Library.BundleThom.InverseFrameContinuityHelpers
public import HodgeLean.Foundations.Library.BundleThom.InverseFrameEvaluationHelpers
public import HodgeLean.Foundations.Library.BundleThom.LocalSectionRestrictionHelpers
public import HodgeLean.Foundations.Library.BundleThom.ModuleSectionPullbackHelpers
public import HodgeLean.Foundations.Library.BundleThom.ModuleSectionTransportHelpers
public import HodgeLean.Foundations.Library.BundleThom.UnitCompositionHelpers
public import HodgeLean.Foundations.Library.BundleThom.UnitSpecializationHelpers

@[expose] public section

/-! # Literal scalar rows of actual presentation fibre coordinates -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeLean.Foundations.BundleThom
namespace HodgeLean.Foundations.Program.G32Native

/-- Each canonical free coordinate is the scalar of the same actual pulled row. -/
theorem conormal_unit_free_fibre_coordinate_row {X : Scheme.{0}}
    (x : Spec (CommRingCat.of ℂ) ⟶ X) (k : ℕ)
    (z : (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).obj
      ((Scheme.Modules.pullback x).obj
        (SheafOfModules.unit X.ringCatSheaf ⊞
          SheafOfModules.free (R := X.ringCatSheaf) (Fin k)))) (i : Fin k) :
    (conormalUnitFreeFibreCoordinates x k z).2 i =
      i1_unitPointCoordinates
        ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
          ((Scheme.Modules.pullback x).map
            ((biprod.snd : (SheafOfModules.unit X.ringCatSheaf ⊞
              SheafOfModules.free (R := X.ringCatSheaf) (Fin k)) ⟶
              SheafOfModules.free (R := X.ringCatSheaf) (Fin k)) ≫
                i1_freeSheafProjection X k i) ≫
            (HodgeLean.Foundations.Curves.Picard.LineBundles.pullbackUnit x).hom) z) := by
  rw [conormal_unit_free_fibre_coordinate_snd, i1_freePointCoordinates_projection,
    i1_unitPointCoordinates_apply]
  let F := Scheme.Modules.pullback x
  let G := moduleSpecΓFunctor (R := CommRingCat.of ℂ)
  let A := SheafOfModules.unit X.ringCatSheaf
  let B := SheafOfModules.free (R := X.ringCatSheaf) (Fin k)
  have hc : F.map (biprod.snd : A ⊞ B ⟶ B) ≫
      (SheafOfModules.pullbackObjFreeIso x.toRingCatSheafHom (Fin k)).hom ≫
        i1_freeSheafProjection (Spec ↧ℂ) k i =
      F.map ((biprod.snd : A ⊞ B ⟶ B) ≫ i1_freeSheafProjection X k i) ≫
        (HodgeLean.Foundations.Curves.Picard.LineBundles.pullbackUnit x).hom := by
    rw [← i1_freeSheafProjection_pullback x k i]
    rw [CategoryTheory.Functor.map_comp, Category.assoc]
    rfl
  have hz := congrArg (fun f => (G.map f) z) hc
  simp only [CategoryTheory.Functor.map_comp] at hz
  convert! congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom hz using 1
  all_goals simp only [G, F, CategoryTheory.Functor.map_comp]
  all_goals rfl

end HodgeLean.Foundations.Program.G32Native
