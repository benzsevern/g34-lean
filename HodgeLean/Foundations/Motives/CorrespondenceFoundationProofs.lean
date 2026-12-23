module

public import HodgeLean.Foundations.Motives.CorrespondenceFlatRealizationProofs
public import HodgeLean.Foundations.Motives.CorrespondenceCohomologyPrerequisites
public import HodgeLean.Foundations.Motives.CorrespondenceRealizationLinear
public import HodgeLean.Foundations.Motives.CorrespondenceRepresentativeProofs
public import HodgeLean.Foundations.Motives.CorrespondenceSmoothRealization
public import HodgeLean.Foundations.Motives.CorrespondenceMultiplicationEndpoints
public import HodgeLean.Foundations.Motives.CorrespondenceTopPushforward
public import HodgeLean.Foundations.Motives.CorrespondenceFlatDegreeZero
public import HodgeLean.Foundations.Motives.CorrespondenceGradedBaseChange
public import HodgeLean.Foundations.Motives.CorrespondenceFoundationChecks
public import HodgeLean.Foundations.Motives.CorrespondenceQuotient
public import HodgeLean.Foundations.Motives.CorrespondenceCycleRange
public import HodgeLean.Foundations.Motives.CorrespondenceDegreeZero
public import HodgeLean.Foundations.Motives.CorrespondenceTopCycles
public import HodgeLean.Foundations.Motives.CorrespondencePairingEndpoints
public import HodgeLean.Foundations.Motives.CorrespondenceIntersectionGrading
public import HodgeLean.Foundations.Motives.CorrespondencePushGrading
public import HodgeLean.Foundations.Motives.CorrespondenceProjection
public import HodgeLean.Foundations.Motives.CorrespondenceFlatPrincipal
public import HodgeLean.Foundations.Motives.CorrespondenceClosedChowBaseChange

@[expose] public section

/-! # Graded correspondence prerequisites

Quotient grading, cycle realization and intersection formulas are separate contracts.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Graded prerequisite `graded_quotient_comparison` for correspondence actions and composition.
Source: Fulton, Intersection Theory, second edition, §§1.3, 8.3. -/
theorem graded_quotient_comparison_aux (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n p : ℕ) (hX : TopologicalSpace.dim X.left = n) (hp : p ≤ n) :
    ∃ e : ((a3i_codimCycles X.left ℚ p) ⧸
      (a2_ratEquivDim X.left ℚ (n - p)).comap (a3i_codimCycles X.left ℚ p).subtype) ≃+
        chowPiece X.left (p : ℤ),
      ∀ c : a3i_codimCycles X.left ℚ p,
        (e (QuotientAddGroup.mk c)).val = cycleQuotient X.left c.val := by
  exact gradedQuotientComparison X n p hX hp

example := graded_quotient_comparison_example

/-- Graded prerequisite `realize_range` for correspondence actions and composition.
Source: Fulton §19.1. -/
theorem realize_range_aux (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n p : ℕ) (hX : TopologicalSpace.dim X.left = n) (hp : p ≤ n) :
    Set.range (fun a : chowPiece X.left (p : ℤ) => realize X p a.val) =
      {v : HQ X (2 * p) | v ∈ algebraicCycleClassSpan X p} := by
  apply Set.Subset.antisymm
  · exact realize_range_subset X p
  · intro v hv
    obtain ⟨c, hc⟩ := exists_codimCycle_of_mem_span X p v hv
    have hpiece : cycleQuotient X.left c.val ∈ chowPiece X.left (p : ℤ) := by
      simp only [chowPiece, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
      exact AddSubgroup.mem_map.mpr ⟨c.val, c.property, rfl⟩
    exact ⟨⟨cycleQuotient X.left c.val, hpiece⟩,
      (realize_representative_aux X p c.val).trans hc⟩

example := realize_range_example

/-- Graded prerequisite `chow_projection_formula` for correspondence actions and composition.
Source: Fulton Proposition 8.1.1. -/
theorem chow_projection_formula_aux (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (Y : Over (Spec ↧ℂ)) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (hp : p ≤ nX) (hq : q ≤ nY)
    (k : ℕ) (hk : k ≤ nY) (hkdeg : p + nY = k + nX) (hs : k + q ≤ nY)
    (f : X ⟶ Y) [IsProper f.left] [Flat f.left]
    (a : a3i_ChowTotal X.left) (b : a3i_ChowTotal Y.left)
    (ha : a ∈ chowPiece X.left (p : ℤ)) (hb : b ∈ chowPiece Y.left (q : ℤ)) :
    push X Y f (a3i_chowMul X.left a (flat X Y f b)) =
      a3i_chowMul Y.left (push X Y f a) b := by
  exact chow_projection_formula_total f a b

example := chow_projection_formula_example

/-- Graded prerequisite `chow_flat_base_change` for correspondence actions and composition.
Source: Fulton Proposition 1.7. -/
theorem chow_flat_base_change_aux (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (Y : Over (Spec ↧ℂ)) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (X' Y' : Over (Spec ↧ℂ))
    [IsIntegral X'.left] [Smooth X'.hom] [IsProjective X'.hom]
    [IsIntegral Y'.left] [Smooth Y'.hom] [IsProjective Y'.hom]
    (nX nY nX' nY' p q : ℕ)
    (hX : TopologicalSpace.dim X.left = nX) (hY : TopologicalSpace.dim Y.left = nY)
    (hX' : TopologicalSpace.dim X'.left = nX') (hY' : TopologicalSpace.dim Y'.left = nY')
    (hp : p ≤ nX) (hp' : p ≤ nX') (hq : q ≤ nY) (hq' : q ≤ nY')
    (hd : p + nY = q + nX) (hd' : p + nY' = q + nX')
    (f : X ⟶ Y) (g : Y' ⟶ Y) (g' : X' ⟶ X) (f' : X' ⟶ Y')
    [IsProper f.left] [IsProper f'.left] [Flat g.left] [Flat g'.left]
    (hsq : IsPullback g' f' f g)
    (a : a3i_ChowTotal X.left) (ha : a ∈ chowPiece X.left (p : ℤ)) :
    flat Y' Y g (push X Y f a) = push X' Y' f' (flat X' X g' a) := by
  classical
  have hs : IsPullback g'.left f'.left f.left g.left := hsq.map (Over.forget (Spec ↧ℂ))
  simp only [chowPiece, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] at ha
  obtain ⟨c, hc, rfl⟩ := AddSubgroup.mem_map.mp ha
  rw [push_cycleQuotient f c, flat_cycleQuotient g,
    flat_cycleQuotient g' c, push_cycleQuotient f']
  exact congrArg (cycleQuotient Y'.left)
    (graded_flat_base_change_cycles nX nY nX' nY' p q hX hY hX' hY' hp' hq'
      hd hd' f g g' f' hs c hc)

example := chow_flat_base_change_example

end HodgeLean.Foundations.Motives
