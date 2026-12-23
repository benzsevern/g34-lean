module

public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorClosedSectionBilinear
public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalCycleClosedSectionEquiv

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives

/-- Actual tensoring of global cocycles is bilinear over the integers. -/
def additiveSheafTensorGlobalCycleBilinear (Y : TopCat.{0})
    (I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (p q : ℕ) :
    (TopCat.Sheaf.globalSectionsComplexInt Y
      (I.extend ComplexShape.embeddingUpNat)).cycles (p : ℤ) →ₗ[ℤ]
    (TopCat.Sheaf.globalSectionsComplexInt Y
      (J.extend ComplexShape.embeddingUpNat)).cycles (q : ℤ) →ₗ[ℤ]
    (TopCat.Sheaf.globalSectionsComplexInt Y
      ((additiveSheafTensorComplex Y I J).extend ComplexShape.embeddingUpNat)).cycles
        ((p + q : ℕ) : ℤ) :=
  let eI := extendedGlobalCycleSectionAddEquiv Y I p
  let eJ := extendedGlobalCycleSectionAddEquiv Y J q
  let eT := extendedGlobalCycleSectionAddEquiv Y (additiveSheafTensorComplex Y I J) (p + q)
  ((additiveSheafTensorClosedSectionBilinear Y I J p q).compl₁₂
    eI.toAddMonoidHom.toIntLinearMap eJ.toAddMonoidHom.toIntLinearMap).compr₂
      eT.symm.toAddMonoidHom.toIntLinearMap

end HodgeLean.Foundations.Motives
