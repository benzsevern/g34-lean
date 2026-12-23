module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativePairingDegreeTransport

@[expose] public section

/-! # Pullback evaluation on transported actual homology classes -/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Motives

/-- Original relative pullback evaluation retains its naturality when the
homology input is transported along an explicit degree equality. -/
theorem relativePairing_pullback_degree_transport
    (P Q : TopPair) (f : P ⟶ Q) (m n : ℕ) (h : m = n)
    (α : RelativeCohomology ℚ Q n) (v : RelativeHomology ℚ P m) :
    relativeCohomologyEquivDualHomology ℚ Q n α (h ▸ relativeHomologyMap ℚ m f v) =
      relativeCohomologyEquivDualHomology ℚ P n
        (relativeCohomologyMap ℚ n f α) (h ▸ v) := by
  subst n
  rw [relativeCohomologyEquivDualHomology_relativeCohomologyMap]

end HodgeLean.Foundations.Motives
