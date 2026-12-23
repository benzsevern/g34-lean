module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamPresheafComplex

@[expose] public section

/-! # Actual holomorphic cutoff complexes below their cutoff
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The actual holomorphic cutoff complex vanishes in every smaller form degree. -/
theorem filteredHolomorphicDeRhamPresheafComplex_isZero_X (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] (p i : ℕ) (hi : i < p) :
    IsZero ((filteredHolomorphicDeRhamPresheafComplex X d p).X i) := by
  let e : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℕ) :=
    ComplexShape.embeddingUp'Add (1 : ℕ) p
  letI : e.IsRelIff := deRhamUpNatCutoffIsRelIff p
  apply (holomorphicDeRhamPresheafComplex X d).isZero_stupidTrunc_X e i
  intro j hj
  change j + p = i at hj
  omega

end HodgeLean.Foundations.Motives
