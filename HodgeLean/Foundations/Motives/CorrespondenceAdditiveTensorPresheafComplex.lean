module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorPresheafBicomplex
public import HodgeLean.Foundations.Motives.CorrespondenceUpNatTensorSigns
public import Mathlib.Algebra.Homology.TotalComplex

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- The total tensor complex of two actual additive presheaf complexes. -/
def additiveTensorPresheafComplex (Y : TopCat.{0})
    (K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ) :
    CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ :=
  (additiveTensorPresheafBicomplex Y K L).total (.up ℕ)

end HodgeLean.Foundations.Motives
