module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafTensorComparison
public import HodgeLean.Foundations.Motives.CorrespondencePresheafToSheafTargetNaturality
public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafComplexMapComposition

@[expose] public section

/-! # Target maps for actual tensor comparisons
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Tensor comparisons commute with maps of both actual sheaf targets. -/
theorem additivePresheafTensorComparison_target (Y : TopCat.{0})
    (K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ)
    {I J I' J' : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ}
    (f : (additiveSheafificationComplexFunctor Y).obj K ⟶ I)
    (g : (additiveSheafificationComplexFunctor Y).obj L ⟶ J)
    (u : I ⟶ I') (v : J ⟶ J') :
    additivePresheafTensorComparison Y K L I J f g ≫ additiveSheafTensorComplexMap Y u v =
      additivePresheafTensorComparison Y K L I' J' (f ≫ u) (g ≫ v) := by
  dsimp only [additivePresheafTensorComparison, additiveSheafTensorComplexMap]
  rw [← Functor.map_comp, additiveTensorPresheafComplexMap_comp,
    ← additivePresheafComplexToSheaf_target_naturality,
    ← additivePresheafComplexToSheaf_target_naturality]

end HodgeLean.Foundations.Motives
