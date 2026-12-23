module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafTensorComparison
public import HodgeLean.Foundations.Motives.CorrespondencePresheafToSheafSourceNaturality
public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafComplexMapComposition

@[expose] public section

/-! # Source maps for actual tensor comparisons
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Tensor comparisons commute with maps of both original presheaf complexes. -/
theorem additivePresheafTensorComparison_source (Y : TopCat.{0})
    {K L K' L' : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ}
    (I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ)
    (u : K ⟶ K') (v : L ⟶ L')
    (f : (additiveSheafificationComplexFunctor Y).obj K' ⟶ I)
    (g : (additiveSheafificationComplexFunctor Y).obj L' ⟶ J) :
    additivePresheafTensorComparison Y K L I J
      ((additiveSheafificationComplexFunctor Y).map u ≫ f)
      ((additiveSheafificationComplexFunctor Y).map v ≫ g) =
    (additiveSheafificationComplexFunctor Y).map (additiveTensorPresheafComplexMap Y u v) ≫
      additivePresheafTensorComparison Y K' L' I J f g := by
  dsimp only [additivePresheafTensorComparison]
  rw [additivePresheafComplexToSheaf_source_naturality,
    additivePresheafComplexToSheaf_source_naturality,
    ← Functor.map_comp, additiveTensorPresheafComplexMap_comp]

end HodgeLean.Foundations.Motives
