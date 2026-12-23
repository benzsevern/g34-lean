module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.ScalarActionPullback

@[expose] public section

/-! # Transporting actual scalar automorphisms of lines

The left unit comparison identifies scalar conjugation before and after pullback.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- Actual line pullback carries scalar actions to the pulled-back scalar action. -/
theorem scalarActionIso_pullback {X Y : Scheme} (f : X ⟶ Y) (L : Line Y)
    (a : unit Y ≅ unit Y) :
    (Scheme.Modules.pullback f).map (scalarActionIso L.module a).hom =
      (scalarActionIso ((Scheme.Modules.pullback f).obj L.module)
        ((pullbackUnit f).symm ≪≫ (Scheme.Modules.pullback f).mapIso a ≪≫ pullbackUnit f)).hom := by
  let F := Scheme.Modules.pullback f
  let b : unit X ≅ unit X := (pullbackUnit f).symm ≪≫ F.mapIso a ≪≫ pullbackUnit f
  let k := (scalarActionIso (F.obj L.module) b).hom
  have hk : (tensorUnit (F.obj L.module)).hom ≫ k =
      tensorMap b.hom (𝟙 (F.obj L.module)) ≫ (tensorUnit (F.obj L.module)).hom := by
    simp only [k, scalarActionIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.hom_inv_id_assoc, tensorIso_hom, Iso.refl_hom]
  have hs := pullbackLeftUnitIso_scalar f L a
  change F.map (tensorMap a.hom (𝟙 L.module)) ≫ (pullbackLeftUnitIso f L).hom =
    (pullbackLeftUnitIso f L).hom ≫ tensorMap b.hom (𝟙 (F.obj L.module)) at hs
  have hm : F.map (tensorMap a.hom (𝟙 L.module)) ≫ F.map (tensorUnit L.module).hom =
      F.map (tensorUnit L.module).hom ≫ k := by
    rw [← pullbackLeftUnitIso_multiplication f L, ← Category.assoc, hs]
    simp only [Category.assoc]
    rw [hk]
  change F.map (scalarActionIso L.module a).hom = k
  simp only [scalarActionIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom,
    Iso.refl_hom, Functor.map_comp]
  rw [hm, ← Category.assoc, Iso.inv_hom_id_map, Category.id_comp]

end HodgeLean.Foundations.Curves.Picard.LineBundles
