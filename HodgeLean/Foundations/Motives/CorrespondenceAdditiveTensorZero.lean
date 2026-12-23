module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorBifunctorInstances

@[expose] public section

/-! # Zero maps of the actual tensor bifunctor
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The actual sectionwise tensor bifunctor preserves zero maps in its first factor. -/
instance additiveTensorPresheafBifunctor_preservesZero (C : Type) [Category C] :
    (additiveTensorPresheafBifunctor C).PreservesZeroMorphisms := by
  letI := additiveTensorPresheafBifunctor_additive C
  infer_instance

/-- The actual sectionwise tensor bifunctor preserves zero maps in its second factor. -/
instance additiveTensorPresheafBifunctor_obj_preservesZero (C : Type) [Category C]
    (F : Cᵒᵖ ⥤ AddCommGrpCat) :
    ((additiveTensorPresheafBifunctor C).obj F).PreservesZeroMorphisms := by
  letI := additiveTensorPresheafBifunctor_obj_additive C F
  infer_instance

end HodgeLean.Foundations.Motives
