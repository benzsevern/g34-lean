module

public import HodgeLean.Foundations.LefschetzOneOne.GagaGlobalSectionGeneratorMaps
public import HodgeLean.Foundations.LefschetzOneOne.GagaFiniteBiproductCoordinates
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian

@[expose] public section

/-! # One retained global generator family from a finite free coefficient frame -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits Opposite
open scoped BigOperators
namespace HodgeLean.Foundations.LefschetzOneOne

/-- A specified finite free frame supplies one global section family
whose original coefficient map is surjective on every site object. -/
theorem finite_frame_global_generators
    {C : Type} [Category C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat]
    {R : Sheaf J RingCat} (M : SheafOfModules.{0} R)
    (I : Type) [Fintype I]
    (e : M ≅ SheafOfModules.free (R := R) I) :
    ∃ s : I → M.sections, ∀ X : Cᵒᵖ,
      Function.Surjective (globalSectionGeneratorMap M s X) := by
  classical
  let B : I → SheafOfModules R := fun _ => SheafOfModules.unit R
  letI : HasFiniteBiproducts (SheafOfModules R) := Abelian.hasFiniteBiproducts
  let eb : M ≅ ⨁ B := e ≪≫ (biproduct.isoCoproduct B).symm
  let s : I → M.sections := fun i => M.unitHomEquiv (biproduct.ι B i ≫ eb.inv)
  refine ⟨s, ?_⟩
  intro X y
  let G : SheafOfModules R ⥤ AddCommGrpCat :=
    SheafOfModules.forget R ⋙ PresheafOfModules.toPresheaf R.obj ⋙
      (evaluation Cᵒᵖ AddCommGrpCat).obj X
  letI : G.Additive := { map_add := by intros; rfl }
  let c := additiveFunctor_frameCoordinates G B eb
  let a : I → R.obj.obj X := c y
  have hc (i : I) (b : R.obj.obj X) :
      G.map (biproduct.ι B i ≫ eb.inv) b = b • (s i).eval X := by
    change (biproduct.ι B i ≫ eb.inv).val.app X b =
      b • (biproduct.ι B i ≫ eb.inv).val.app X (1 : R.obj.obj X)
    simpa only [smul_eq_mul, mul_one] using
      ((biproduct.ι B i ≫ eb.inv).val.app X).hom.map_smul b (1 : R.obj.obj X)
  have hdec := c.symm_apply_apply y
  change G.map eb.inv (∑ i, G.map (biproduct.ι B i) (a i)) = y at hdec
  refine ⟨a, ?_⟩
  change (∑ i, a i • (s i).eval X) = y
  rw [map_sum] at hdec
  have heq : (∑ i, a i • (s i).eval X) =
      ∑ i, G.map eb.inv (G.map (biproduct.ι B i) (a i)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← ConcreteCategory.comp_apply, ← G.map_comp]
    exact (hc i (a i)).symm
  exact heq.trans hdec

end HodgeLean.Foundations.LefschetzOneOne
