module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafTensorComparison
public import HodgeLean.Foundations.Motives.CorrespondencePresheafToSheafHomotopy
public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafComplexHomotopy

@[expose] public section

/-! # Homotopies of actual tensor comparisons
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Homotopies in both target maps induce a homotopy of their actual tensor comparisons. -/
def additivePresheafTensorComparisonHomotopy (Y : TopCat.{0})
    (K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ)
    (I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ)
    {f f' : (additiveSheafificationComplexFunctor Y).obj K ⟶ I}
    {g g' : (additiveSheafificationComplexFunctor Y).obj L ⟶ J}
    (hf : Homotopy f f') (hg : Homotopy g g') :
    Homotopy (additivePresheafTensorComparison Y K L I J f g)
      (additivePresheafTensorComparison Y K L I J f' g') :=
  (additiveSheafificationFunctor Y).mapHomotopy
    (additiveTensorPresheafComplexMapHomotopy Y
      (additivePresheafComplexToSheafHomotopy Y K hf)
      (additivePresheafComplexToSheafHomotopy Y L hg))

end HodgeLean.Foundations.Motives
