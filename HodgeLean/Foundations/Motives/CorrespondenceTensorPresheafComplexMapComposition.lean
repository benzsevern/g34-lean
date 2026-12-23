module

public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafComplexMap
public import HodgeLean.Foundations.Motives.CorrespondenceTensorComplexMapComposition

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- Actual presheaf tensor complex maps preserve composition in both factors. -/
theorem additiveTensorPresheafComplexMap_comp (Y : TopCat.{0})
    {K L K' L' K'' L'' : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ}
    (f : K ⟶ K') (g : L ⟶ L') (f' : K' ⟶ K'') (g' : L' ⟶ L'') :
    additiveTensorPresheafComplexMap Y f g ≫ additiveTensorPresheafComplexMap Y f' g' =
      additiveTensorPresheafComplexMap Y (f ≫ f') (g ≫ g') := by
  letI := additiveTensorPresheafBifunctor_additive (Opens Y)
  letI := additiveTensorPresheafBifunctor_obj_additive (Opens Y)
  exact tensorComplexMap_comp (additiveTensorPresheafBifunctor (Opens Y)) (.up ℕ) f f' g g'

end HodgeLean.Foundations.Motives
