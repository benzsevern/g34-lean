module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.OpenPullbackAdjunction
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.PullbackTensor

@[expose] public section

/-! # The actual tensor comparison for open restriction

The comparison is transported from pullback through its canonical restriction isomorphism.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- The actual tensor comparison on a scheme open restriction. -/
def restrictTensorHom {X Y : Scheme} (f : X ⟶ Y) [IsOpenImmersion f] (M N : Y.Modules) :
    (tensor M N).restrict f ⟶ tensor (M.restrict f) (N.restrict f) :=
  ((Scheme.Modules.restrictFunctorIsoPullback f).app (tensor M N)).hom ≫
    pullbackTensorHom f M N ≫ tensorMap
      ((Scheme.Modules.restrictFunctorIsoPullback f).app M).inv
      ((Scheme.Modules.restrictFunctorIsoPullback f).app N).inv

/-- The restriction tensor comparison has the expected explicit adjoint. -/
theorem restrictTensorHom_adjunct {X Y : Scheme} (f : X ⟶ Y) [IsOpenImmersion f]
    (M N : Y.Modules) :
    (Scheme.Modules.restrictAdjunction f).homEquiv _ _ (restrictTensorHom f M N) =
      tensorMap ((Scheme.Modules.restrictAdjunction f).unit.app M)
        ((Scheme.Modules.restrictAdjunction f).unit.app N) ≫
        pushforwardTensorHom f (M.restrict f) (N.restrict f) := by
  let A := Scheme.Modules.pullbackPushforwardAdjunction f
  let B := Scheme.Modules.restrictAdjunction f
  let G := Scheme.Modules.pushforward f
  let E := Scheme.Modules.restrictFunctorIsoPullback f
  let iM := (E.app M).inv
  let iN := (E.app N).inv
  rw [← restrictPullback_adjunct f _ _ (restrictTensorHom f M N)]
  change A.homEquiv _ _ (((E.app (tensor M N)).inv) ≫
    ((E.app (tensor M N)).hom ≫ pullbackTensorHom f M N ≫ tensorMap iM iN)) = _
  rw [Iso.inv_hom_id_assoc, Adjunction.homEquiv_naturality_right, pullbackTensorHom_adjunct]
  change (tensorMap (A.unit.app M) (A.unit.app N) ≫
    pushforwardTensorHom f ((Scheme.Modules.pullback f).obj M)
      ((Scheme.Modules.pullback f).obj N)) ≫ G.map (tensorMap iM iN) = _
  calc
    _ = tensorMap (A.unit.app M) (A.unit.app N) ≫
      (pushforwardTensorHom f ((Scheme.Modules.pullback f).obj M)
        ((Scheme.Modules.pullback f).obj N) ≫ G.map (tensorMap iM iN)) := by
          simp only [Category.assoc]
    _ = tensorMap (A.unit.app M) (A.unit.app N) ≫
      (tensorMap (G.map iM) (G.map iN) ≫ pushforwardTensorHom f (M.restrict f) (N.restrict f)) := by
          rw [← pushforwardTensorHom_naturality]
    _ = tensorMap (A.unit.app M ≫ G.map iM) (A.unit.app N ≫ G.map iN) ≫
      pushforwardTensorHom f (M.restrict f) (N.restrict f) := by
          rw [← Category.assoc, tensorMap_comp]
    _ = _ := by
      rw [restrictPullback_unit_inv, restrictPullback_unit_inv]

end HodgeLean.Foundations.Curves.Picard.LineBundles
