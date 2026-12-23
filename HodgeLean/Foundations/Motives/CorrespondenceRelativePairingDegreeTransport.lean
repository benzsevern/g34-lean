module

public import HodgeLean.Foundations.Motives.CorrespondenceNormalClassCoordinate

@[expose] public section

/-! # Actual relative evaluation under degree equalities -/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Motives

/-- Transporting both actual relative classes along the same degree
equality preserves the original universal-coefficient evaluation. -/
theorem relativePairing_degree_transport (P : TopPair) (m n : ℕ) (h : m = n)
    (α : RelativeCohomology ℚ P m) (v : RelativeHomology ℚ P m) :
    relativeCohomologyEquivDualHomology ℚ P n (h ▸ α) (h ▸ v) =
      relativeCohomologyEquivDualHomology ℚ P m α v := by
  subst n
  rfl

end HodgeLean.Foundations.Motives
