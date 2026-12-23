module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.CocycleAssociativity
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.TensorLines

@[expose] public section

/-! # Associating actual line tensor products

Matching coordinates compare the two literal sheafified tensor modules.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- Associate matching products using the equivalent triple chart index. -/
def Matching.productAssociator {X : Scheme} (c d e : Cocycle X) :
    Matching.sheaf ((c.product d).product e) ≅ Matching.sheaf (c.product (d.product e)) :=
  Matching.reindexIso ((c.product d).product e) (Equiv.prodAssoc c.I d.I e.I).symm ≪≫
    eqToIso (congrArg Matching.sheaf (Cocycle.product_assoc c d e))

/-- The two actual iterated tensor products of line modules are isomorphic. -/
def Line.tensorAssociator {X : Scheme} (L M N : Line X) :
    HodgeLean.Foundations.Curves.Picard.LineBundles.tensor
      (HodgeLean.Foundations.Curves.Picard.LineBundles.tensor L.module M.module) N.module ≅
      HodgeLean.Foundations.Curves.Picard.LineBundles.tensor L.module
        (HodgeLean.Foundations.Curves.Picard.LineBundles.tensor M.module N.module) :=
  tensorIso (tensorMatchingIso L M) N.frameCover.matchingIso ≪≫
    Matching.productIso (L.frameCover.cocycle.product M.frameCover.cocycle)
      N.frameCover.cocycle ≪≫
    Matching.productAssociator L.frameCover.cocycle M.frameCover.cocycle
      N.frameCover.cocycle ≪≫
    (Matching.productIso L.frameCover.cocycle
      (M.frameCover.cocycle.product N.frameCover.cocycle)).symm ≪≫
    (tensorIso L.frameCover.matchingIso (tensorMatchingIso M N)).symm

end HodgeLean.Foundations.Curves.Picard.LineBundles
