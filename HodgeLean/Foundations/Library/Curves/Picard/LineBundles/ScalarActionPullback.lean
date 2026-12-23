module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.ScalarActions

@[expose] public section

/-! # Scalar actions and actual line pullback

The tensor comparison transports the structure-module automorphism through multiplication.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- The actual left unit pullback comparison intertwines scalar tensor maps. -/
theorem pullbackLeftUnitIso_scalar {X Y : Scheme} (f : X ⟶ Y) (L : Line Y)
    (a : unit Y ≅ unit Y) :
    (Scheme.Modules.pullback f).map (tensorMap a.hom (𝟙 L.module)) ≫
        (pullbackLeftUnitIso f L).hom =
      (pullbackLeftUnitIso f L).hom ≫
        tensorMap ((pullbackUnit f).inv ≫ (Scheme.Modules.pullback f).map a.hom ≫
          (pullbackUnit f).hom) (𝟙 ((Scheme.Modules.pullback f).obj L.module)) := by
  let F := Scheme.Modules.pullback f
  have hn := pullbackTensorHom_naturality f a.hom (𝟙 L.module)
  simp only [CategoryTheory.Functor.map_id] at hn
  have ht : tensorMap (F.map a.hom) (𝟙 (F.obj L.module)) ≫
      tensorMap (pullbackUnit f).hom (𝟙 (F.obj L.module)) =
      tensorMap (pullbackUnit f).hom (𝟙 (F.obj L.module)) ≫
        tensorMap ((pullbackUnit f).inv ≫ F.map a.hom ≫ (pullbackUnit f).hom)
          (𝟙 (F.obj L.module)) := by
    rw [tensorMap_comp, tensorMap_comp]
    simp only [Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc]
  change F.map (tensorMap a.hom (𝟙 L.module)) ≫
      (pullbackTensorHom f (unit Y) L.module ≫
        tensorMap (pullbackUnit f).hom (𝟙 (F.obj L.module))) = _
  rw [← Category.assoc, hn]
  simpa only [pullbackLeftUnitIso, pullbackTensorIso, trivialLine, F, Iso.trans_hom, tensorIso_hom,
    Iso.refl_hom, asIso_hom, Category.assoc] using
    congrArg (fun k => pullbackTensorHom f (unit Y) L.module ≫ k) ht

end HodgeLean.Foundations.Curves.Picard.LineBundles
