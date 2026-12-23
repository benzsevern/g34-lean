module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativePairingDegreeTransport
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeHomologyDegreeTransport

@[expose] public section

/-! # Actual relative cohomology maps under degree equalities
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Motives

/-- Pullback of the original relative coclass commutes with degree transport.
Source: Hatcher, Algebraic Topology, §3.1, cohomology of pairs. -/
theorem relativeCohomologyMap_degree_transport
    (P Q : TopPair) (f : P ⟶ Q) (m n : ℕ) (h : m = n)
    (α : RelativeCohomology ℚ Q m) :
    relativeCohomologyMap ℚ n f (h ▸ α) = h ▸ relativeCohomologyMap ℚ m f α := by
  subst n
  rfl

example (P Q : TopPair) (f : P ⟶ Q) (n : ℕ)
    (α : RelativeCohomology ℚ Q n) :
    relativeCohomologyMap ℚ n f ((Eq.refl n) ▸ α) = (Eq.refl n) ▸ relativeCohomologyMap ℚ n f α := rfl

/-- Moving a degree equality from the coclass to the homology argument
preserves the actual relative evaluation.
Source: Hatcher, Algebraic Topology, §3.1, universal-coefficient evaluation. -/
theorem relativePairing_degree_transport_left (P : TopPair) (m n : ℕ) (h : m = n)
    (α : RelativeCohomology ℚ P n) (v : RelativeHomology ℚ P m) :
    relativeCohomologyEquivDualHomology ℚ P m (h.symm ▸ α) v =
      relativeCohomologyEquivDualHomology ℚ P n α (h ▸ v) := by
  subst n
  rfl

example (P : TopPair) (n : ℕ) (α : RelativeCohomology ℚ P n)
    (v : RelativeHomology ℚ P n) :
    relativeCohomologyEquivDualHomology ℚ P n ((Eq.refl n).symm ▸ α) v =
      relativeCohomologyEquivDualHomology ℚ P n α ((Eq.refl n) ▸ v) := rfl

end HodgeLean.Foundations.Motives
