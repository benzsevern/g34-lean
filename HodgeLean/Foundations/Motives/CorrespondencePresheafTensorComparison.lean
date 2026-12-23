module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafComplexToSheaf
public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorComplexMap

@[expose] public section

/-! # Tensor comparisons from actual presheaf complexes
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Tensor two maps out of sheafified presheaf complexes and sheafify their actual tensor map. -/
def additivePresheafTensorComparison (Y : TopCat.{0})
    (K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ)
    (I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ)
    (f : (additiveSheafificationComplexFunctor Y).obj K ⟶ I)
    (g : (additiveSheafificationComplexFunctor Y).obj L ⟶ J) :
    (additiveSheafificationComplexFunctor Y).obj (additiveTensorPresheafComplex Y K L) ⟶
      additiveSheafTensorComplex Y I J :=
  (additiveSheafificationComplexFunctor Y).map
    (additiveTensorPresheafComplexMap Y
      (additivePresheafComplexToSheaf Y K I f)
      (additivePresheafComplexToSheaf Y L J g))

end HodgeLean.Foundations.Motives
