module

public import HodgeLean.Foundations.Motives.CorrespondenceFlatDescent
public import HodgeLean.Foundations.Motives.CorrespondenceFlatGraphDescent

@[expose] public section

/-! # Principal-cycle inverse images
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- A flat inverse image of a principal generator is rationally equivalent to zero.
Source: Fulton, Intersection Theory, second edition, Proposition 1.7. -/
theorem flatPullback_principal_ratAll {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left]
    (k : ℕ) (w : Y.left) (φ : (cycleComponent Y.left w).functionField)
    (hw : Order.height w = (k + 1 : ℕ)) (hφ : φ ≠ 0) :
    ccm3_flatPullback f.left (a2_principalCycle Y.left ℚ w φ) ∈ a3i_ratAll X.left := by
  exact flatPullback_ratAll_graph f _ (principalCycle_mem_ratAll Y w φ hφ)

/-- Flat inverse image preserves total rational equivalence. -/
theorem flatPullback_ratAll {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] (a : AlgebraicCycle Y.left ℚ) (ha : a ∈ a3i_ratAll Y.left) :
    ccm3_flatPullback f.left a ∈ a3i_ratAll X.left :=
  (flatPullback_ratAll_iff_principal f).mpr (flatPullback_principal_ratAll f) a ha

/-- Flat inverse image agrees with the literal inverse-image cycle on every quotient representative. -/
theorem flat_cycleQuotient {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] (a : AlgebraicCycle Y.left ℚ) :
    flat X Y f (cycleQuotient Y.left a) =
      cycleQuotient X.left (ccm3_flatPullback f.left a) :=
  (flat_cycleQuotient_iff_ratAll f).mpr (flatPullback_ratAll f) a

/-- Flat inverse image preserves each codimension piece of the total Chow quotient. -/
theorem flat_mem_piece {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] (p : ℕ) (a : a3i_ChowTotal Y.left)
    (ha : a ∈ chowPiece Y.left (p : ℤ)) :
    flat X Y f a ∈ chowPiece X.left (p : ℤ) := by
  have hrep : a ∈ (a3i_codimCycles Y.left ℚ p).map (cycleQuotient Y.left) := by
    simpa only [chowPiece, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] using ha
  obtain ⟨c, hc, hca⟩ := hrep
  rw [← hca, flat_cycleQuotient]
  exact flatPullback_cycleQuotient_mem_piece f p c hc

end HodgeLean.Foundations.Motives
