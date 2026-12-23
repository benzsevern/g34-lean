module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorPresheafBicomplex

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- Two maps of actual presheaf complexes induce their tensor bicomplex map. -/
def additiveTensorPresheafBicomplexMap (Y : TopCat.{0})
    {K L K' L' : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ}
    (f : K ⟶ K') (g : L ⟶ L') :
    additiveTensorPresheafBicomplex Y K L ⟶ additiveTensorPresheafBicomplex Y K' L' := by
  letI := additiveTensorPresheafBifunctor_additive (Opens Y)
  letI := additiveTensorPresheafBifunctor_obj_additive (Opens Y)
  let B := (additiveTensorPresheafBifunctor (Opens Y)).mapBifunctorHomologicalComplex
    (.up ℕ) (.up ℕ)
  exact (B.map f).app L ≫ (B.obj K').map g

end HodgeLean.Foundations.Motives
