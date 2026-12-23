module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.PullbackTensorComposition

@[expose] public section

/-! # Coherence of actual pullback tensor comparisons

The composite and iterated comparison maps have the same module adjoint.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- Tensor comparison commutes with the actual module pullback composition isomorphism. -/
theorem pullbackTensorHom_composition {X Y Z : Scheme} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M N : Z.Modules) :
    pullbackTensorHom (f ≫ g) M N ≫
        tensorMap ((Scheme.Modules.pullbackComp f g).app M).inv
          ((Scheme.Modules.pullbackComp f g).app N).inv =
      ((Scheme.Modules.pullbackComp f g).app (tensor M N)).inv ≫
        (Scheme.Modules.pullback f).map (pullbackTensorHom g M N) ≫
        pullbackTensorHom f ((Scheme.Modules.pullback g).obj M)
          ((Scheme.Modules.pullback g).obj N) := by
  let F := Scheme.Modules.pullback f
  let H := Scheme.Modules.pullback g
  let G := Scheme.Modules.pushforward f
  let K := Scheme.Modules.pushforward g
  let J := Scheme.Modules.pushforward (f ≫ g)
  let A := (Scheme.Modules.pullbackPushforwardAdjunction g).comp
    (Scheme.Modules.pullbackPushforwardAdjunction f)
  let B := Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)
  let E := Scheme.Modules.pullbackComp f g
  let Q := Scheme.Modules.pushforwardComp f g
  let iM := (E.app M).inv
  let iN := (E.app N).inv
  have hM : A.unit.app M ≫ (Q.app (F.obj (H.obj M))).hom = B.unit.app M ≫ J.map iM :=
    pullbackComp_unit f g M
  have hN : A.unit.app N ≫ (Q.app (F.obj (H.obj N))).hom = B.unit.app N ≫ J.map iN :=
    pullbackComp_unit f g N
  apply (B.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, pullbackTensorHom_adjunct, pullbackComp_adjunct]
  simp only [Functor.comp_obj]
  erw [iteratedPullbackTensor_adjunct f g M N]
  change (tensorMap (B.unit.app M) (B.unit.app N) ≫
    pushforwardTensorHom (f ≫ g) ((Scheme.Modules.pullback (f ≫ g)).obj M)
      ((Scheme.Modules.pullback (f ≫ g)).obj N)) ≫ J.map (tensorMap iM iN) =
    (tensorMap (A.unit.app M) (A.unit.app N) ≫
      pushforwardTensorHom g (G.obj (F.obj (H.obj M))) (G.obj (F.obj (H.obj N))) ≫
      K.map (pushforwardTensorHom f (F.obj (H.obj M)) (F.obj (H.obj N)))) ≫
      (Q.app (tensor (F.obj (H.obj M)) (F.obj (H.obj N)))).hom
  calc
    _ = tensorMap (B.unit.app M) (B.unit.app N) ≫
        (pushforwardTensorHom (f ≫ g) ((Scheme.Modules.pullback (f ≫ g)).obj M)
          ((Scheme.Modules.pullback (f ≫ g)).obj N) ≫ J.map (tensorMap iM iN)) := by
          simp only [Category.assoc]
    _ = tensorMap (B.unit.app M) (B.unit.app N) ≫
        (tensorMap (J.map iM) (J.map iN) ≫
          pushforwardTensorHom (f ≫ g) (F.obj (H.obj M)) (F.obj (H.obj N))) := by
          rw [← pushforwardTensorHom_naturality]
          rfl
    _ = tensorMap (B.unit.app M ≫ J.map iM) (B.unit.app N ≫ J.map iN) ≫
        pushforwardTensorHom (f ≫ g) (F.obj (H.obj M)) (F.obj (H.obj N)) := by
          rw [← Category.assoc, tensorMap_comp]
    _ = tensorMap (A.unit.app M ≫ (Q.app (F.obj (H.obj M))).hom)
        (A.unit.app N ≫ (Q.app (F.obj (H.obj N))).hom) ≫
        pushforwardTensorHom (f ≫ g) (F.obj (H.obj M)) (F.obj (H.obj N)) := by
          rw [← hM, ← hN]
    _ = _ := by
      rw [← tensorMap_comp, Category.assoc, pushforwardTensorHom_composition]
      simp only [Category.assoc]
      rfl

end HodgeLean.Foundations.Curves.Picard.LineBundles
