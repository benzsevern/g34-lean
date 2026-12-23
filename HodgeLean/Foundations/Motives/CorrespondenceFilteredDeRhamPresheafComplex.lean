module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamPresheafComplexProduct
public import HodgeLean.Foundations.Motives.CorrespondenceUpNatCutoff

@[expose] public section

/-! # Actual holomorphic presheaf forms above a degree cutoff
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The actual natural-degree holomorphic complex with all form degrees below the cutoff removed. -/
def filteredHolomorphicDeRhamPresheafComplex (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] (p : ℕ) :
    CochainComplex (TopCat.Presheaf AddCommGrpCat (TopCat.of (ComplexPoint X))) ℕ := by
  let e : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℕ) :=
    ComplexShape.embeddingUp'Add (1 : ℕ) p
  letI : e.IsRelIff := deRhamUpNatCutoffIsRelIff p
  exact (holomorphicDeRhamPresheafComplex X d).stupidTrunc e

end HodgeLean.Foundations.Motives
