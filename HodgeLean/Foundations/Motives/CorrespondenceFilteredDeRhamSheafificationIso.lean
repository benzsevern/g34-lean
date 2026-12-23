module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamSheafificationIso
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamPresheafComplex
public import HodgeLean.Foundations.Motives.CorrespondenceNaturalCochainCutoff
public import HodgeLean.Foundations.Motives.CorrespondenceTruncationMap

@[expose] public section

/-! # Actual sheafification preserves holomorphic degree cutoffs
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- Sheafifying the actual holomorphic cutoff gives the same cutoff of the original sheaf complex. -/
def filteredHolomorphicDeRhamSheafificationIso (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] (p : ℕ) :
    (additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
        (filteredHolomorphicDeRhamPresheafComplex X d p) ≅
      naturalCochainCutoff (holomorphicDeRhamComplex X d) p := by
  let e : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℕ) :=
    ComplexShape.embeddingUp'Add (1 : ℕ) p
  letI : e.IsRelIff := deRhamUpNatCutoffIsRelIff p
  exact (mapStupidTruncCanonicalIso (additiveSheafificationFunctor (TopCat.of (ComplexPoint X)))
    (holomorphicDeRhamPresheafComplex X d) e) ≪≫
    ((e.stupidTruncFunctor (TopCat.Sheaf AddCommGrpCat (TopCat.of (ComplexPoint X)))).mapIso
      (holomorphicDeRhamSheafificationIso X d))

end HodgeLean.Foundations.Motives
