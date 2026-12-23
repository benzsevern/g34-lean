module

public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafComplexMap
public import Mathlib.Algebra.Homology.BifunctorHomotopy

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace HomologicalComplex
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- Actual presheaf tensor complex maps preserve homotopies in both factors. -/
def additiveTensorPresheafComplexMapHomotopy (Y : TopCat.{0})
    {K L K' L' : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ}
    {f f' : K ⟶ K'} {g g' : L ⟶ L'} (hf : Homotopy f f') (hg : Homotopy g g') :
    Homotopy (additiveTensorPresheafComplexMap Y f g)
      (additiveTensorPresheafComplexMap Y f' g') := by
  letI := additiveTensorPresheafBifunctor_additive (Opens Y)
  letI := additiveTensorPresheafBifunctor_obj_additive (Opens Y)
  exact (mapBifunctorMapHomotopy₁ hf g (additiveTensorPresheafBifunctor (Opens Y)) (.up ℕ)).trans
    (mapBifunctorMapHomotopy₂ f' hg (additiveTensorPresheafBifunctor (Opens Y)) (.up ℕ))

end HodgeLean.Foundations.Motives
