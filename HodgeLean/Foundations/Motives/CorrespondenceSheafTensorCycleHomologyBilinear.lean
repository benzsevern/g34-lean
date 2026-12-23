module

public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorGlobalCycleBilinear

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives

/-- Project the actual integer-bilinear tensor cocycle map to the tensor cohomology group. -/
def additiveSheafTensorGlobalCycleHomologyBilinear (Y : TopCat.{0})
    (I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (p q : ℕ) :
    (TopCat.Sheaf.globalSectionsComplexInt Y
      (I.extend ComplexShape.embeddingUpNat)).cycles (p : ℤ) →ₗ[ℤ]
    (TopCat.Sheaf.globalSectionsComplexInt Y
      (J.extend ComplexShape.embeddingUpNat)).cycles (q : ℤ) →ₗ[ℤ]
    (TopCat.Sheaf.globalSectionsComplexInt Y
      ((additiveSheafTensorComplex Y I J).extend ComplexShape.embeddingUpNat)).homology
        ((p + q : ℕ) : ℤ) :=
  (additiveSheafTensorGlobalCycleBilinear Y I J p q).compr₂
    ((TopCat.Sheaf.globalSectionsComplexInt Y
      ((additiveSheafTensorComplex Y I J).extend ComplexShape.embeddingUpNat)).homologyπ
        ((p + q : ℕ) : ℤ)).hom.toIntLinearMap

end HodgeLean.Foundations.Motives
