module

public import HodgeLean.Foundations.Motives.CorrespondenceConstantComplexProduct

@[expose] public section

/-! # The zero summand of actual constant complex multiplication
-/
noncomputable section
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- On the zero summand, actual complex multiplication is the original constant presheaf multiplication. -/
theorem constantPresheafComplexProduct_summand (R : Type) [CommRing R] (Y : TopCat.{0}) :
    additiveTensorPresheafComplexInclusion Y (constantAdditivePresheafComplex Y (AddCommGrpCat.of R))
        (constantAdditivePresheafComplex Y (AddCommGrpCat.of R)) 0 0 0 rfl ≫
      (constantPresheafComplexProduct R Y).f 0 = constantAdditivePresheafProduct R Y := by
  letI := additiveTensorPresheafBifunctor_preservesZero (Opens Y)
  letI := additiveTensorPresheafBifunctor_obj_preservesZero (Opens Y)
  simp only [constantPresheafComplexProduct, CochainComplex.toSingle₀Equiv_symm_apply_f_zero]
  exact HomologicalComplex.ι_mapBifunctorDesc
    (K₁ := constantAdditivePresheafComplex Y (AddCommGrpCat.of R))
    (K₂ := constantAdditivePresheafComplex Y (AddCommGrpCat.of R))
    (F := additiveTensorPresheafBifunctor (Opens Y)) (c := .up ℕ) (j := 0)
    (fun p q h => by
      have hp : p = 0 := by change p + q = 0 at h; omega
      have hq : q = 0 := by change p + q = 0 at h; omega
      subst p
      subst q
      exact constantAdditivePresheafProduct R Y) 0 0 rfl

end HodgeLean.Foundations.Motives
