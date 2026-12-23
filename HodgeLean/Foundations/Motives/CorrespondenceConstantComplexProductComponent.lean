module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantPresheafProduct
public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafComplexInclusion
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorZero

@[expose] public section

/-! # Actual constant multiplication on total tensor degree zero
-/
noncomputable section
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The unique zero bidegree carries the actual multiplication of constant presheaves. -/
def constantPresheafComplexProductComponent (R : Type) [CommRing R] (Y : TopCat.{0}) :
    (additiveTensorPresheafComplex Y (constantAdditivePresheafComplex Y (AddCommGrpCat.of R))
      (constantAdditivePresheafComplex Y (AddCommGrpCat.of R))).X 0 ⟶
    TopCat.Presheaf.const Y (AddCommGrpCat.of R) := by
  letI := additiveTensorPresheafBifunctor_preservesZero (Opens Y)
  letI := additiveTensorPresheafBifunctor_obj_preservesZero (Opens Y)
  exact HomologicalComplex.mapBifunctorDesc (fun p q h => by
    have hp : p = 0 := by change p + q = 0 at h; omega
    have hq : q = 0 := by change p + q = 0 at h; omega
    subst p
    subst q
    exact constantAdditivePresheafProduct R Y)

end HodgeLean.Foundations.Motives
