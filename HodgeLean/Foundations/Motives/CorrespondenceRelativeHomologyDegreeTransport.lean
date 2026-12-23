module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCrossHomology

@[expose] public section

/-! # Original relative homology maps under degree equalities -/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Motives

/-- Original relative homology transport commutes with the actual pair map. -/
theorem relativeHomologyMap_degree_transport
    (P Q : TopPair) (f : P ⟶ Q) (m n : ℕ) (h : m = n)
    (v : RelativeHomology ℚ P m) :
    relativeHomologyMap ℚ n f (h ▸ v) = h ▸ relativeHomologyMap ℚ m f v := by
  subst n
  rfl

end HodgeLean.Foundations.Motives
