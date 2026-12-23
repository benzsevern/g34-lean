module

public import HodgeLean.Foundations.Motives.CorrespondenceCycleClassPushIso
public import HodgeLean.Foundations.Motives.CorrespondenceRepresentativeProofs
public import HodgeLean.Foundations.Motives.CorrespondenceDescent

@[expose] public section

/-! # Isomorphism pushforward on the original graded Chow quotient
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Pushforward by an isomorphism realizes as inverse pullback on every
original graded Chow piece.
Source: Fulton, Intersection Theory, §§1.4 and 19.1. -/
theorem realize_push_iso {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [IsIso f] (p : ℕ) (a : a3i_ChowTotal X.left)
    (ha : a ∈ chowPiece X.left (p : ℤ)) :
    realize Y p (push X Y f a) = homPullback (inv f) (2 * p) (realize X p a) := by
  classical
  letI : IsIso f.left := by
    change IsIso ((Over.forget (Spec ↧ℂ)).map f)
    infer_instance
  simp only [chowPiece, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] at ha
  obtain ⟨c, hc, rfl⟩ := AddSubgroup.mem_map.mp ha
  rw [push_cycleQuotient f c, realize_representative_aux, realize_representative_aux]
  exact cycleClass_pushforward_iso f p c hc

#print axioms realize_push_iso
end HodgeLean.Foundations.Motives
