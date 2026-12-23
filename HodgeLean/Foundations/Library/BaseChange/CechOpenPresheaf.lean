module

public import HodgeLean.Foundations.Library.BaseChange.AffineOpenCechTransport
public import HodgeLean.Foundations.Library.BaseChange.OrderedGlobalSections

@[expose] public section

/-! # The actual section presheaf on intersections with a fixed open -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory Opposite
namespace AlgebraicGeometry.OModulePresheaf
open Scheme.TwoAffineOpenCover
variable {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)}
    (F : OModulePresheaf f) (W : X.Opens)

/-- Sections on `W ∩ U`, with the original restriction maps and structural
action restricted from `U`. -/
def onOpen : OModulePresheaf f where
  obj U := F.obj (W ⊓ U)
  addCommGroup U := inferInstance
  module U := inferInstance
  moduleSections U := Module.compHom (F.obj (W ⊓ U))
    (X.presheaf.map (homOfLE (inf_le_right : W ⊓ U ≤ U)).op).hom
  isScalarTower U := by
    letI := algebraOfHom f U
    letI := algebraOfHom f (W ⊓ U)
    letI : Module Γ(X, U) (F.obj (W ⊓ U)) := Module.compHom _
      (X.presheaf.map (homOfLE (inf_le_right : W ⊓ U ≤ U)).op).hom
    apply IsScalarTower.of_algebraMap_smul
    intro r x
    change (restrictAlgHom f (inf_le_right : W ⊓ U ≤ U))
      (algebraMap R Γ(X, U) r) • x = r • x
    rw [AlgHom.commutes, IsScalarTower.algebraMap_smul]
  res h := F.res (inf_le_inf_left W h)
  res_smul {U U'} h a x := by
    letI : Module Γ(X, U') (F.obj (W ⊓ U')) := Module.compHom _
      (X.presheaf.map (homOfLE (inf_le_right : W ⊓ U' ≤ U')).op).hom
    letI : Module Γ(X, U) (F.obj (W ⊓ U)) := Module.compHom _
      (X.presheaf.map (homOfLE (inf_le_right : W ⊓ U ≤ U)).op).hom
    change F.res (inf_le_inf_left W h)
      ((X.presheaf.map (homOfLE (inf_le_right : W ⊓ U' ≤ U')).op).hom a • x) =
      (X.presheaf.map (homOfLE (inf_le_right : W ⊓ U ≤ U)).op).hom
        ((X.presheaf.map (homOfLE h).op).hom a) • F.res (inf_le_inf_left W h) x
    rw [F.res_smul]
    apply congrArg (fun b => b • F.res (inf_le_inf_left W h) x)
    change ((X.presheaf.map _ ≫ X.presheaf.map _).hom a) =
      ((X.presheaf.map _ ≫ X.presheaf.map _).hom a)
    rw [← X.presheaf.map_comp, ← X.presheaf.map_comp]
    rfl
  res_refl U := F.res_refl _
  res_comp h h' := F.res_comp _ _

/-- The differential of `onOpen` is exactly the checked restricted differential. -/
theorem onOpen_d (K : X.OrderedAffineCover) (q : ℕ) :
    (F.onOpen W).d K q = F.dOn K W q := rfl

/-- Restricting all sections to an open gives a presheaf morphism. -/
def toOnOpen : Hom F (F.onOpen W) where
  app U := F.res inf_le_right
  app_smul U a x := F.res_smul inf_le_right a x
  naturality h := by
    ext x
    exact (F.res_res _ _ x).trans (F.res_res _ _ x).symm

/-- A pair of module presheaves, with componentwise original actions. -/
def pair (G : OModulePresheaf f) : OModulePresheaf f where
  obj U := F.obj U × G.obj U
  addCommGroup U := inferInstance
  module U := inferInstance
  moduleSections U := inferInstance
  isScalarTower U := by
    letI := algebraOfHom f U
    infer_instance
  res h := (F.res h).prodMap (G.res h)
  res_smul h a x := Prod.ext (F.res_smul h a x.1) (G.res_smul h a x.2)
  res_refl U := by
    apply LinearMap.ext
    intro x
    exact congrArg₂ Prod.mk (F.res_refl_apply U x.1) (G.res_refl_apply U x.2)
  res_comp h h' := by
    apply LinearMap.ext
    intro x
    exact congrArg₂ Prod.mk (F.res_res h h' x.1).symm (G.res_res h h' x.2).symm

#print axioms onOpen
#print axioms onOpen_d
#print axioms toOnOpen
#print axioms pair
end AlgebraicGeometry.OModulePresheaf
