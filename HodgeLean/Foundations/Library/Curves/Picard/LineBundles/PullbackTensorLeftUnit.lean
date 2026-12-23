module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.PushforwardTensorUnit
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.TensorFunctor
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.PullbackTensor

@[expose] public section

/-! # Actual left tensor unit under arbitrary pullback

The adjoint tensor comparison retains scalar multiplication on every module.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- The actual pullback tensor comparison preserves the left unit action. -/
theorem pullbackTensorHom_leftUnit {X Y : Scheme} (f : X ⟶ Y) (M : Y.Modules) :
    pullbackTensorHom f (unit Y) M ≫
        tensorMap (pullbackUnit f).hom (𝟙 ((Scheme.Modules.pullback f).obj M)) ≫
        (tensorUnit ((Scheme.Modules.pullback f).obj M)).hom =
      (Scheme.Modules.pullback f).map (tensorUnit M).hom := by
  let F := Scheme.Modules.pullback f
  let G := Scheme.Modules.pushforward f
  let A := Scheme.Modules.pullbackPushforwardAdjunction f
  let u := (pullbackUnit f).hom
  let eta : M ⟶ G.obj (F.obj M) := A.unit.app M
  have hu : A.unit.app (unit Y) ≫ G.map u = pushforwardUnit f := pullbackUnit_adjunct f
  have hr : A.homEquiv _ _ (F.map (tensorUnit M).hom) =
      (tensorUnit M).hom ≫ eta := by
    simpa only [Adjunction.homEquiv_unit, Functor.id_map, Functor.comp_map] using
      (A.unit.naturality (tensorUnit M).hom).symm
  apply (A.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, pullbackTensorHom_adjunct, hr, Functor.map_comp]
  change (tensorMap (A.unit.app (unit Y)) (eta) ≫
      pushforwardTensorHom f (F.obj (unit Y)) (F.obj M)) ≫
        (G.map (tensorMap u (𝟙 (F.obj M))) ≫ G.map (tensorUnit (F.obj M)).hom) = _
  calc
    _ = (tensorMap (A.unit.app (unit Y)) (eta) ≫
        (tensorMap (G.map u) (G.map (𝟙 (F.obj M))) ≫
          pushforwardTensorHom f (unit X) (F.obj M))) ≫
        G.map (tensorUnit (F.obj M)).hom := by
      simpa only [Category.assoc] using congrArg
        (fun k => (tensorMap (A.unit.app (unit Y)) (eta) ≫ k) ≫
          G.map (tensorUnit (F.obj M)).hom)
        (pushforwardTensorHom_naturality f u (𝟙 (F.obj M))).symm
    _ = tensorMap (pushforwardUnit f) (eta) ≫
        pushforwardTensorHom f (unit X) (F.obj M) ≫ G.map (tensorUnit (F.obj M)).hom := by
      rw [← Category.assoc, tensorMap_comp, hu]
      rw [G.map_id (F.obj M), Category.comp_id (eta)]
      simp only [Category.assoc]
    _ = tensorMap (𝟙 (unit Y)) (eta) ≫
        (tensorMap (pushforwardUnit f) (𝟙 (G.obj (F.obj M))) ≫
          pushforwardTensorHom f (unit X) (F.obj M) ≫ G.map (tensorUnit (F.obj M)).hom) := by
      have ht : tensorMap (𝟙 (unit Y)) (eta) ≫
          tensorMap (pushforwardUnit f) (𝟙 (G.obj (F.obj M))) =
          tensorMap (pushforwardUnit f) (eta) := by
        rw [tensorMap_comp]
        rw [Category.id_comp (pushforwardUnit f), Category.comp_id (eta)]
      simpa only [Category.assoc] using congrArg
        (fun k => k ≫ pushforwardTensorHom f (unit X) (F.obj M) ≫
          G.map (tensorUnit (F.obj M)).hom) ht.symm
    _ = tensorMap (𝟙 (unit Y)) (eta) ≫
        (tensorUnit (G.obj (F.obj M))).hom := by rw [pushforwardTensorHom_leftUnit]
    _ = _ := tensorUnit_naturality (eta)

end HodgeLean.Foundations.Curves.Picard.LineBundles
