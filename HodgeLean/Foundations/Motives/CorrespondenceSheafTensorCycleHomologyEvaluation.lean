module

public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorCycleHomologyBilinear
public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorGlobalCycle

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives

/-- Evaluate the actual bilinear cycle-to-cohomology tensor map. -/
theorem additiveSheafTensorGlobalCycleHomologyBilinear_apply (Y : TopCat.{0})
    (I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (p q : ℕ)
    (z : (TopCat.Sheaf.globalSectionsComplexInt Y
      (I.extend ComplexShape.embeddingUpNat)).cycles (p : ℤ))
    (w : (TopCat.Sheaf.globalSectionsComplexInt Y
      (J.extend ComplexShape.embeddingUpNat)).cycles (q : ℤ)) :
    additiveSheafTensorGlobalCycleHomologyBilinear Y I J p q z w =
      (TopCat.Sheaf.globalSectionsComplexInt Y
        ((additiveSheafTensorComplex Y I J).extend ComplexShape.embeddingUpNat)).homologyπ
          ((p + q : ℕ) : ℤ) (additiveSheafTensorGlobalCycle Y I J p q z w) :=
  rfl

end HodgeLean.Foundations.Motives
