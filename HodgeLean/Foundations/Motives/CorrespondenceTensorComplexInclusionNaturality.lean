module

public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafComplexInclusion
public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafComplexMap
public import HodgeLean.Foundations.Motives.CorrespondenceTensorBicomplexMapComponent

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- The actual tensor complex map preserves each literal bidegree inclusion. -/
theorem additiveTensorPresheafComplexInclusion_naturality (Y : TopCat.{0})
    {K L K' L' : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ}
    (f : K ⟶ K') (g : L ⟶ L') (p q n : ℕ) (h : p + q = n) :
    additiveTensorPresheafComplexInclusion Y K L p q n h ≫
      (additiveTensorPresheafComplexMap Y f g).f n =
    additiveTensorPresheafMap (f.f p) (g.f q) ≫
      additiveTensorPresheafComplexInclusion Y K' L' p q n h := by
  letI := additiveTensorPresheafBifunctor_preservesZero (Opens Y)
  letI := additiveTensorPresheafBifunctor_obj_preservesZero (Opens Y)
  change HomologicalComplex₂.ιTotal _ (.up ℕ) p q n h ≫
    (HomologicalComplex₂.total.map (additiveTensorPresheafBicomplexMap Y f g) (.up ℕ)).f n = _
  rw [HomologicalComplex₂.ιTotal_map, additiveTensorPresheafBicomplexMap_f_f]
  rfl

end HodgeLean.Foundations.Motives
