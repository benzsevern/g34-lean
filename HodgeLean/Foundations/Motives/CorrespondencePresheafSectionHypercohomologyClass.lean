module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafSheafifiedGlobalCycle
public import HodgeLean.Foundations.ComplexSheafSingularParts.EdgeMap

@[expose] public section

/-! # Actual hypercohomology classes of closed presheaf sections
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The actual edge class of a closed presheaf section after sheafification. -/
def presheafSectionHypercohomologyClass (X : Over (Spec ↧ℂ))
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of (ComplexPoint X))) ℕ)
    (n : ℕ) (a : (K.X n).obj (op ⊤)) (ha : (K.d n (n + 1)).app (op ⊤) a = 0) :
    ℍ^(n : ℤ)(X; ((additiveSheafificationComplexFunctor _).obj K).extend
      ComplexShape.embeddingUpNat) :=
  globalSectionsToHypercohomology X _ (n : ℤ)
    ((TopCat.Sheaf.globalSectionsComplexInt _
      (((additiveSheafificationComplexFunctor _).obj K).extend ComplexShape.embeddingUpNat)).homologyπ
        (n : ℤ) (presheafSheafifiedGlobalCycle _ K n a ha))

end HodgeLean.Foundations.Motives
