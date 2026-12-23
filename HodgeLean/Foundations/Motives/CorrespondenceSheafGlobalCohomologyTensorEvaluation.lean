module

public import HodgeLean.Foundations.Motives.CorrespondenceSheafGlobalCohomologyTensorProduct
public import HodgeLean.Foundations.Motives.CorrespondenceIntegerBilinearDescentEvaluation

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Evaluation of the actual cohomology tensor operation on global cycle classes. -/
theorem additiveSheafGlobalCohomologyTensorProduct_apply (Y : TopCat.{0})
    (I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (p q : ℕ)
    (z : (TopCat.Sheaf.globalSectionsComplexInt Y
      (I.extend ComplexShape.embeddingUpNat)).cycles (p : ℤ))
    (w : (TopCat.Sheaf.globalSectionsComplexInt Y
      (J.extend ComplexShape.embeddingUpNat)).cycles (q : ℤ)) :
    additiveSheafGlobalCohomologyTensorProduct Y I J p q
      ((TopCat.Sheaf.globalSectionsComplexInt Y
        (I.extend ComplexShape.embeddingUpNat)).homologyπ (p : ℤ) z)
      ((TopCat.Sheaf.globalSectionsComplexInt Y
        (J.extend ComplexShape.embeddingUpNat)).homologyπ (q : ℤ) w) =
      additiveSheafTensorGlobalCycleHomologyBilinear Y I J p q z w := by
  apply integerBilinearDescendSurjective_apply

end HodgeLean.Foundations.Motives
