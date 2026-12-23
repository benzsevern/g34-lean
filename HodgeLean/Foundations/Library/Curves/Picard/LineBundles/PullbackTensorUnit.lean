module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.UnitPullback

@[expose] public section

/-! # Pullback tensor comparison on the structure module

The adjunction calculation identifies the tensor comparison with invertible unit maps.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- The pullback tensor comparison agrees with multiplication of actual unit modules. -/
theorem pullbackTensorHom_unit {X Y : Scheme} (f : X ⟶ Y) :
    pullbackTensorHom f (unit Y) (unit Y) ≫
        tensorMap (pullbackUnit f).hom (pullbackUnit f).hom ≫ (tensorUnit (unit X)).hom =
      (Scheme.Modules.pullback f).map (tensorUnit (unit Y)).hom ≫ (pullbackUnit f).hom := by
  let F := Scheme.Modules.pullback f
  let G := Scheme.Modules.pushforward f
  let A := Scheme.Modules.pullbackPushforwardAdjunction f
  let U := unit Y
  let V := unit X
  let u := pushforwardUnit f
  let v := (pullbackUnit f).hom
  have hu : A.unit.app U ≫ G.map v = u := pullbackUnit_adjunct f
  apply (A.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left,
    pullbackTensorHom_adjunct, pullbackUnit_adjunct, Functor.map_comp]
  change (tensorMap (A.unit.app U) (A.unit.app U) ≫
    pushforwardTensorHom f (F.obj U) (F.obj U)) ≫
      (G.map (tensorMap v v) ≫ G.map (tensorUnit V).hom) = (tensorUnit U).hom ≫ u
  calc
    _ = (tensorMap (A.unit.app U) (A.unit.app U) ≫
        (pushforwardTensorHom f (F.obj U) (F.obj U) ≫ G.map (tensorMap v v))) ≫
        G.map (tensorUnit V).hom := by simp only [Category.assoc]
    _ = (tensorMap (A.unit.app U) (A.unit.app U) ≫
        (tensorMap (G.map v) (G.map v) ≫ pushforwardTensorHom f V V)) ≫
        G.map (tensorUnit V).hom := by rw [← pushforwardTensorHom_naturality]
    _ = tensorMap (A.unit.app U ≫ G.map v) (A.unit.app U ≫ G.map v) ≫
        pushforwardTensorHom f V V ≫ G.map (tensorUnit V).hom := by
          rw [← Category.assoc, tensorMap_comp]
          simp only [Category.assoc]
    _ = tensorMap u u ≫ pushforwardTensorHom f V V ≫ G.map (tensorUnit V).hom := by rw [hu]
    _ = (tensorUnit U).hom ≫ u := pushforwardUnit_tensor f

/-- The actual pullback tensor comparison is invertible for structure modules. -/
theorem pullbackTensorHom_unit_isIso {X Y : Scheme} (f : X ⟶ Y) :
    IsIso (pullbackTensorHom f (unit Y) (unit Y)) := by
  haveI : IsIso (tensorMap (pullbackUnit f).hom (pullbackUnit f).hom) := by
    rw [← tensorIso_hom]
    infer_instance
  haveI : IsIso ((pullbackTensorHom f (unit Y) (unit Y) ≫
      tensorMap (pullbackUnit f).hom (pullbackUnit f).hom) ≫ (tensorUnit (unit X)).hom) := by
    rw [Category.assoc, pullbackTensorHom_unit]
    infer_instance
  haveI : IsIso (pullbackTensorHom f (unit Y) (unit Y) ≫
      tensorMap (pullbackUnit f).hom (pullbackUnit f).hom) :=
    IsIso.of_isIso_comp_right _ (tensorUnit (unit X)).hom
  exact IsIso.of_isIso_comp_right _ (tensorMap (pullbackUnit f).hom (pullbackUnit f).hom)

/-- Pullback tensor comparison is invertible for globally trivial modules. -/
theorem pullbackTensorHom_isIso_of_unitIso {X Y : Scheme} (f : X ⟶ Y)
    {M N : Y.Modules} (e : M ≅ unit Y) (g : N ≅ unit Y) :
    IsIso (pullbackTensorHom f M N) := by
  haveI : IsIso (pullbackTensorHom f (unit Y) (unit Y)) := pullbackTensorHom_unit_isIso f
  haveI : IsIso (tensorMap e.hom g.hom) := tensorMap_isIso _ _
  haveI : IsIso (tensorMap ((Scheme.Modules.pullback f).map e.hom)
      ((Scheme.Modules.pullback f).map g.hom)) := tensorMap_isIso _ _
  haveI : IsIso (pullbackTensorHom f M N ≫
      tensorMap ((Scheme.Modules.pullback f).map e.hom)
        ((Scheme.Modules.pullback f).map g.hom)) := by
    rw [← pullbackTensorHom_naturality]
    infer_instance
  exact IsIso.of_isIso_comp_right _
    (tensorMap ((Scheme.Modules.pullback f).map e.hom) ((Scheme.Modules.pullback f).map g.hom))

end HodgeLean.Foundations.Curves.Picard.LineBundles
