module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.AdjunctionComparison
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.PushforwardTensorComposition

@[expose] public section

/-! # Composition of pullback tensor comparisons

The composite adjunction identifies both iterated tensor maps on actual modules.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- The adjoint of the iterated pullback tensor map uses the iterated pushforward tensor map. -/
theorem iteratedPullbackTensor_adjunct {X Y Z : Scheme} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M N : Z.Modules) :
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
      (Scheme.Modules.pullbackPushforwardAdjunction f)).homEquiv _ _
      ((Scheme.Modules.pullback f).map (pullbackTensorHom g M N) ≫
        pullbackTensorHom f ((Scheme.Modules.pullback g).obj M)
          ((Scheme.Modules.pullback g).obj N)) =
    tensorMap
        (((Scheme.Modules.pullbackPushforwardAdjunction g).comp
          (Scheme.Modules.pullbackPushforwardAdjunction f)).unit.app M)
        (((Scheme.Modules.pullbackPushforwardAdjunction g).comp
          (Scheme.Modules.pullbackPushforwardAdjunction f)).unit.app N) ≫
      pushforwardTensorHom g
        ((Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj
          ((Scheme.Modules.pullback g).obj M)))
        ((Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj
          ((Scheme.Modules.pullback g).obj N))) ≫
      (Scheme.Modules.pushforward g).map
        (pushforwardTensorHom f
          ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M))
          ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj N))) := by
  let F := Scheme.Modules.pullback f
  let H := Scheme.Modules.pullback g
  let G := Scheme.Modules.pushforward f
  let K := Scheme.Modules.pushforward g
  let A := Scheme.Modules.pullbackPushforwardAdjunction f
  let B := Scheme.Modules.pullbackPushforwardAdjunction g
  rw [Adjunction.comp_homEquiv]
  change B.homEquiv _ _ (A.homEquiv _ _
    (F.map (pullbackTensorHom g M N) ≫ pullbackTensorHom f (H.obj M) (H.obj N))) = _
  rw [Adjunction.homEquiv_naturality_left, pullbackTensorHom_adjunct,
    Adjunction.homEquiv_naturality_right, pullbackTensorHom_adjunct, Functor.map_comp]
  change (tensorMap (B.unit.app M) (B.unit.app N) ≫
      pushforwardTensorHom g (H.obj M) (H.obj N)) ≫
      (K.map (tensorMap (A.unit.app (H.obj M)) (A.unit.app (H.obj N))) ≫
        K.map (pushforwardTensorHom f (F.obj (H.obj M)) (F.obj (H.obj N)))) = _
  calc
    _ = (tensorMap (B.unit.app M) (B.unit.app N) ≫
        (pushforwardTensorHom g (H.obj M) (H.obj N) ≫
          K.map (tensorMap (A.unit.app (H.obj M)) (A.unit.app (H.obj N))))) ≫
        K.map (pushforwardTensorHom f (F.obj (H.obj M)) (F.obj (H.obj N))) := by
          simp only [Category.assoc]
    _ = (tensorMap (B.unit.app M) (B.unit.app N) ≫
        (tensorMap (K.map (A.unit.app (H.obj M))) (K.map (A.unit.app (H.obj N))) ≫
          pushforwardTensorHom g (G.obj (F.obj (H.obj M))) (G.obj (F.obj (H.obj N))))) ≫
        K.map (pushforwardTensorHom f (F.obj (H.obj M)) (F.obj (H.obj N))) := by
          rw [← pushforwardTensorHom_naturality]
          rfl
    _ = tensorMap (B.unit.app M ≫ K.map (A.unit.app (H.obj M)))
        (B.unit.app N ≫ K.map (A.unit.app (H.obj N))) ≫
        pushforwardTensorHom g (G.obj (F.obj (H.obj M))) (G.obj (F.obj (H.obj N))) ≫
        K.map (pushforwardTensorHom f (F.obj (H.obj M)) (F.obj (H.obj N))) := by
          rw [← Category.assoc, tensorMap_comp]
          simp only [Category.assoc]
    _ = _ := by
      simp only [Adjunction.comp_unit_app]
      rfl

end HodgeLean.Foundations.Curves.Picard.LineBundles
