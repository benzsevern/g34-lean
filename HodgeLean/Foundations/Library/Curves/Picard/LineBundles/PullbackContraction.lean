module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.LinePullbackTensor
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.TensorComparisons

@[expose] public section

/-! # Pullback of actual line contractions

The invertible tensor comparison transports reciprocal evaluation.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- Reciprocal line evaluation after arbitrary scheme pullback. -/
def Line.pullbackDualContraction {X Y : Scheme} (f : X ⟶ Y) (L : Line Y) :
    HodgeLean.Foundations.Curves.Picard.LineBundles.tensor
      ((Scheme.Modules.pullback f).obj L.dual.module)
      ((Scheme.Modules.pullback f).obj L.module) ≅ unit X :=
  (pullbackTensorIso f L.dual L).symm ≪≫
    (Scheme.Modules.pullback f).mapIso
      (tensorSymmetry L.dual.module L.module ≪≫ L.contraction) ≪≫ pullbackUnit f

end HodgeLean.Foundations.Curves.Picard.LineBundles
