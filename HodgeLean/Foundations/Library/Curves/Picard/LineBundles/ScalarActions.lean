module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.TensorFunctor
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.PullbackTensorLeftUnit
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.LinePullbackTensor

@[expose] public section

/-! # Actual scalar automorphisms of module sheaves

A structure-module automorphism acts through the literal tensor unit comparison.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- A structure-module automorphism acts on an actual module through tensor multiplication. -/
def scalarActionIso {X : Scheme} (M : X.Modules) (a : unit X ≅ unit X) : M ≅ M :=
  (tensorUnit M).symm ≪≫ tensorIso a (Iso.refl M) ≪≫ tensorUnit M

/-- The actual pullback comparison from a unit tensor to its pulled-back unit tensor. -/
def pullbackLeftUnitIso {X Y : Scheme} (f : X ⟶ Y) (L : Line Y) :
    (Scheme.Modules.pullback f).obj (tensor (unit Y) L.module) ≅
      tensor (unit X) ((Scheme.Modules.pullback f).obj L.module) :=
  pullbackTensorIso f (trivialLine Y) L ≪≫ tensorIso (pullbackUnit f) (Iso.refl _)

/-- The unit tensor comparison carries the actual multiplication map. -/
theorem pullbackLeftUnitIso_multiplication {X Y : Scheme} (f : X ⟶ Y) (L : Line Y) :
    (pullbackLeftUnitIso f L).hom ≫
        (tensorUnit ((Scheme.Modules.pullback f).obj L.module)).hom =
      (Scheme.Modules.pullback f).map (tensorUnit L.module).hom :=
  pullbackTensorHom_leftUnit f L.module

end HodgeLean.Foundations.Curves.Picard.LineBundles
