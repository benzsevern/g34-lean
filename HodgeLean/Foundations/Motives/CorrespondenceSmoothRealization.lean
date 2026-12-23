module

public import HodgeLean.Foundations.Motives.CorrespondenceFlatPrincipal
public import HodgeLean.Foundations.Motives.CorrespondenceTopCycles
public import HodgeLean.Adapters.CycleClassPullbackSpan

@[expose] public section

/-! # Smooth pullback and top-degree realization
-/

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Smooth inverse image realizes as cohomological pullback in a common top degree.
Source: Fulton, Intersection Theory, second edition, §§1.7, 19.1. -/
theorem flat_realize_top_smooth {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (n : ℕ) (hX : dim X.left = n) (hY : dim Y.left = n)
    (f : X ⟶ Y) [Smooth f.left] (a : a3i_ChowTotal Y.left)
    (ha : a ∈ chowPiece Y.left (n : ℤ)) :
    realize X n (flat X Y f a) = homPullback f (2 * n) (realize Y n a) := by
  classical
  simp only [chowPiece, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] at ha
  obtain ⟨c, hc, rfl⟩ := AddSubgroup.mem_map.mp ha
  rw [flat_cycleQuotient f c, realize_representative_top X n hX,
    realize_representative_top Y n hY]
  exact (ccm6_homPullback_cycleClass f n c hc).symm

end HodgeLean.Foundations.Motives
