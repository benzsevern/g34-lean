module

public import HodgeLean.Foundations.Program.G34Native.AttachmentRealizationMap
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

@[expose] public section

/-! # Compactness of the finite labelled quotient -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

instance {G : Type} [Group G] [Finite G] {r : ℕ} (g : Fin r → G) :
    CompactSpace (AttachmentPieces g) := by
  classical
  letI := Fintype.ofFinite G
  letI : Finite (hg2_Vert g) := inferInstance
  letI : Finite (hg2_Edge G r) := inferInstance
  letI : Finite (hg2_Tri G r) := inferInstance
  letI : CompactSpace (Convexity.StdSimplex ℝ (Fin 3)) := inferInstance
  exact inferInstanceAs (CompactSpace ((Σ _ : hg2_Vert g, Unit) ⊕
    (Σ _ : hg2_Edge G r, unitInterval) ⊕
      (Σ _ : hg2_Tri G r, Convexity.StdSimplex ℝ (Fin 3))))

/-- The labelled realization is compact because its finitely many model cells are compact.
Source: Hatcher, Algebraic Topology, §2.1; finite realizations and the quotient topology. -/
theorem attachment_realization_compact {G : Type} [Group G] [Finite G] {r : ℕ}
    (g : Fin r → G) : CompactSpace (AttachmentRealization g) := by
  exact inferInstanceAs (CompactSpace (Quotient (attachmentSetoid g)))

#print axioms attachment_realization_compact
end HodgeLean.Foundations.Program.G34Native
