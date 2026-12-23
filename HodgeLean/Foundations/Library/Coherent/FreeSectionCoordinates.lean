module

public import HodgeLean.Foundations.LefschetzOneOne.GagaFiniteFrameGlobalGenerators

@[expose] public section

/-! # Finite free section coordinates for the H4 matrix transport -/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits Opposite
open scoped BigOperators
open HodgeLean.Foundations.LefschetzOneOne
namespace HodgeLean.Foundations.Library.Coherent

variable {C : Type} [Category C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{0}] [J.WEqualsLocallyBijective AddCommGrpCat.{0}]
  {R : Sheaf J RingCat.{0}} {I : Type} [Fintype I]

local instance : HasFiniteBiproducts (SheafOfModules.{0} R) :=
  Abelian.hasFiniteBiproducts

/-- The finite biproduct presentation of the specified free sheaf. -/
def freeBiproductIso (R : Sheaf J RingCat.{0}) (I : Type) [Fintype I] :
    SheafOfModules.free (R := R) I ≅ ⨁ (fun _ : I => SheafOfModules.unit R) :=
  (biproduct.isoCoproduct _).symm

/-- Coordinate projections of a finite free sheaf, retained as sheaf morphisms. -/
def freeCoordinateProjection (i : I) :
    SheafOfModules.free (R := R) I ⟶ SheafOfModules.unit R :=
  (freeBiproductIso R I).hom ≫ biproduct.π (fun _ : I => SheafOfModules.unit R) i

/-- Coordinate inclusions dual to the retained projections. -/
def freeCoordinateInclusion (i : I) :
    SheafOfModules.unit R ⟶ SheafOfModules.free (R := R) I :=
  biproduct.ι (fun _ : I => SheafOfModules.unit R) i ≫ (freeBiproductIso R I).inv

/-- Actual section coordinates obtained by evaluating the finite biproduct. -/
def freeSectionCoordinates (U : Cᵒᵖ) :
    (SheafOfModules.free (R := R) I).val.obj U ≃+ (I → R.obj.obj U) :=
  additiveFunctor_frameCoordinates
    (SheafOfModules.forget R ⋙ PresheafOfModules.toPresheaf R.obj ⋙
      (evaluation Cᵒᵖ AddCommGrpCat).obj U)
    (fun _ : I => SheafOfModules.unit R) (freeBiproductIso R I)

/-- Coordinates are evaluations of the original sheaf projections. -/
theorem freeSectionCoordinates_apply (U : Cᵒᵖ)
    (z : (SheafOfModules.free (R := R) I).val.obj U) (i : I) :
    freeSectionCoordinates U z i = (freeCoordinateProjection i).val.app U z := by
  exact additiveFunctor_frameCoordinates_apply
    (SheafOfModules.forget R ⋙ PresheafOfModules.toPresheaf R.obj ⋙
      (evaluation Cᵒᵖ AddCommGrpCat).obj U)
    (fun _ : I => SheafOfModules.unit R) (freeBiproductIso R I) z i

/-- A local scalar acts on each coordinate through the same scalar. -/
theorem freeSectionCoordinates_smul (U : Cᵒᵖ) (r : R.obj.obj U)
    (z : (SheafOfModules.free (R := R) I).val.obj U) :
    freeSectionCoordinates U (r • z) = r • freeSectionCoordinates U z := by
  funext i
  simp only [freeSectionCoordinates_apply, Pi.smul_apply]
  exact ((freeCoordinateProjection i).val.app U).hom.map_smul r z

/-- Coordinates commute with the original presheaf restriction. -/
theorem freeSectionCoordinates_restrict {U V : Cᵒᵖ} (f : U ⟶ V)
    (z : (SheafOfModules.free (R := R) I).val.obj U) (i : I) :
    freeSectionCoordinates V ((SheafOfModules.free (R := R) I).val.restrictₛₗ f z) i =
      R.obj.map f (freeSectionCoordinates U z i) := by
  simp only [freeSectionCoordinates_apply]
  exact ConcreteCategory.congr_hom ((freeCoordinateProjection i).val.naturality f) z

/-- The inverse coordinates keep the original inclusions rather than choosing lifts. -/
theorem freeSectionCoordinates_symm (U : Cᵒᵖ) (v : I → R.obj.obj U) :
    (freeSectionCoordinates U).symm v =
      ∑ i, (freeCoordinateInclusion i).val.app U (v i) := by
  change (freeBiproductIso R I).inv.val.app U
    (∑ i, (biproduct.ι (fun _ : I => SheafOfModules.unit R) i).val.app U (v i)) = _
  rw [map_sum]
  rfl

/-- The original finite free inclusions give a bijective coefficient map on every object. -/
theorem finite_free_global_coordinates :
    ∃ s : I → (SheafOfModules.free (R := R) I).sections,
      ∀ U : Cᵒᵖ, Function.Bijective
        (globalSectionGeneratorMap (SheafOfModules.free (R := R) I) s U) := by
  let s : I → (SheafOfModules.free (R := R) I).sections := fun i =>
    (SheafOfModules.free (R := R) I).unitHomEquiv (freeCoordinateInclusion i)
  refine ⟨s, fun U => ?_⟩
  have h (v : I → R.obj.obj U) :
      globalSectionGeneratorMap (SheafOfModules.free (R := R) I) s U v =
        (freeSectionCoordinates U).symm v := by
    rw [freeSectionCoordinates_symm]
    apply Finset.sum_congr rfl
    intro i _
    change v i • (freeCoordinateInclusion (R := R) i).val.app U (1 : R.obj.obj U) =
      (freeCoordinateInclusion (R := R) i).val.app U (v i)
    simpa only [smul_eq_mul, mul_one] using
      (((freeCoordinateInclusion (R := R) i).val.app U).hom.map_smul (v i) (1 : R.obj.obj U)).symm
  change Function.Bijective (fun v =>
    globalSectionGeneratorMap (SheafOfModules.free (R := R) I) s U v)
  rw [show (fun v => globalSectionGeneratorMap (SheafOfModules.free (R := R) I) s U v) =
    (fun v => (freeSectionCoordinates (R := R) (I := I) U).symm v) from funext h]
  exact (freeSectionCoordinates (R := R) (I := I) U).symm.bijective

#print axioms freeBiproductIso
#print axioms freeCoordinateProjection
#print axioms freeCoordinateInclusion
#print axioms freeSectionCoordinates
#print axioms freeSectionCoordinates_apply
#print axioms freeSectionCoordinates_smul
#print axioms freeSectionCoordinates_restrict
#print axioms freeSectionCoordinates_symm
#print axioms finite_free_global_coordinates
end HodgeLean.Foundations.Library.Coherent
