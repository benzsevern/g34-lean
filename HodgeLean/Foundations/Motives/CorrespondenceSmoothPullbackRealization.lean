module

public import HodgeLean.Foundations.Motives.CorrespondenceFlatPrincipal
public import HodgeLean.Foundations.Motives.CorrespondenceRepresentativeProofs
public import HodgeLean.Adapters.CycleClassPullbackSpan

@[expose] public section

/-! # Actual smooth pullback realization for normalized product trace
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Smooth Chow pullback realizes as pullback in every codimension. -/
theorem realize_smooth_flat_pullback {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Smooth f.left] (p : ℕ) (a : a3i_ChowTotal Y.left)
    (ha : a ∈ chowPiece Y.left (p : ℤ)) :
    realize X p (flat X Y f a) = homPullback f (2 * p) (realize Y p a) := by
  simp only [chowPiece, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] at ha
  obtain ⟨c, hc, rfl⟩ := AddSubgroup.mem_map.mp ha
  rw [flat_cycleQuotient f c, realize_representative_aux, realize_representative_aux]
  exact (ccm6_homPullback_cycleClass f p c hc).symm

end HodgeLean.Foundations.Motives
