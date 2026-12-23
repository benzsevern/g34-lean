module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorPresheafComplex

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- The literal bidegree inclusion into an actual total tensor complex of presheaves. -/
def additiveTensorPresheafComplexInclusion (Y : TopCat.{0})
    (K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ)
    (p q n : ℕ) (h : p + q = n) :
    additiveTensorPresheaf (K.X p) (L.X q) ⟶ (additiveTensorPresheafComplex Y K L).X n := by
  letI := additiveTensorPresheafBifunctor_preservesZero (Opens Y)
  letI := additiveTensorPresheafBifunctor_obj_preservesZero (Opens Y)
  exact HomologicalComplex.ιMapBifunctor K L (additiveTensorPresheafBifunctor (Opens Y))
    (.up ℕ) p q n h

end HodgeLean.Foundations.Motives
