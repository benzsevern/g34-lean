module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveGroupTensor
public import HodgeLean.Foundations.Motives.CorrespondenceIntegerModuleAdditive
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The integer tensor bifunctor is additive in its first argument. -/
instance additiveGroupTensorBifunctor_additive : additiveGroupTensorBifunctor.Additive := by
  unfold additiveGroupTensorBifunctor
  infer_instance

end HodgeLean.Foundations.Motives
