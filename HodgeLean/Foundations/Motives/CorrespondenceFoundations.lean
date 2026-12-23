module

public import HodgeLean.Foundations.Motives.CorrespondenceFoundationProofs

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
theorem graded_quotient_comparison (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n p : ℕ) (hX : TopologicalSpace.dim X.left = n) (hp : p ≤ n) :
    ∃ e : ((a3i_codimCycles X.left ℚ p) ⧸
      (a2_ratEquivDim X.left ℚ (n - p)).comap (a3i_codimCycles X.left ℚ p).subtype) ≃+
        chowPiece X.left (p : ℤ),
      ∀ c : a3i_codimCycles X.left ℚ p,
        (e (QuotientAddGroup.mk c)).val = cycleQuotient X.left c.val :=
  graded_quotient_comparison_aux X n p hX hp

example := graded_quotient_comparison_example

/-- Graded prerequisite `realize_range` for correspondence actions and composition.
Source: Fulton §19.1. -/
theorem realize_range (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n p : ℕ) (hX : TopologicalSpace.dim X.left = n) (hp : p ≤ n) :
    Set.range (fun a : chowPiece X.left (p : ℤ) => realize X p a.val) =
      {v : HQ X (2 * p) | v ∈ algebraicCycleClassSpan X p} :=
  realize_range_aux X n p hX hp

example := realize_range_example

/-- Graded prerequisite `perfect_complementary_pairing` for correspondence actions and composition.
Source: Hatcher, Algebraic Topology, §3.3, Poincaré duality. -/
theorem perfect_complementary_pairing (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n p q : ℕ) (hX : TopologicalSpace.dim X.left = n) (hd : p + q = n) :
    ∀ l : HQ X (2 * q) →ₗ[ℚ] ℚ, ∃! a : HQ X (2 * p),
      ∀ b : HQ X (2 * q), pairing X n p q hd a b = l b :=
  perfect_complementary_pairing_aux X n p q hX hd

example := perfect_complementary_pairing_example

/-- Graded prerequisite `chow_multiplication_realization` for correspondence actions and composition.
Source: Fulton §§8.3, 19.1. -/
theorem chow_multiplication_realization (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n p q : ℕ) (hX : TopologicalSpace.dim X.left = n) (hpq : p + q ≤ n)
    (a b : a3i_ChowTotal X.left)
    (ha : a ∈ chowPiece X.left (p : ℤ)) (hb : b ∈ chowPiece X.left (q : ℤ)) :
    a3i_chowMul X.left a b ∈ chowPiece X.left ((p + q : ℕ) : ℤ) ∧
    realize X (p + q) (a3i_chowMul X.left a b) =
      (cupProductOf X).cup (by omega) (realize X p a) (realize X q b) :=
  chow_multiplication_realization_aux X n p q hX hpq a b ha hb

example := chow_multiplication_realization_example

/-- Graded prerequisite `proper_pushforward_gysin` for correspondence actions and composition.
Source: Fulton §§1.4, 19.1. -/
theorem proper_pushforward_gysin (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (Y : Over (Spec ↧ℂ)) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (hp : p ≤ nX) (hq : q ≤ nY)
    (hd : p + nY = q + nX)
    (f : X ⟶ Y) [IsProper f.left]
    (a : a3i_ChowTotal X.left) (ha : a ∈ chowPiece X.left (p : ℤ)) :
    push X Y f a ∈ chowPiece Y.left (q : ℤ) ∧
    realize Y q (push X Y f a) = gysin f nX nY p q hq hd (realize X p a) :=
  proper_pushforward_gysin_aux X Y nX nY p q hX hY hp hq hd f a ha

example := proper_pushforward_gysin_example

/-- Graded prerequisite `flat_pullback_realization` for correspondence actions and composition.
Source: Fulton §§1.7, 19.1. -/
theorem flat_pullback_realization (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (Y : Over (Spec ↧ℂ)) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (hpX : p ≤ nX) (hpY : p ≤ nY)
    (f : X ⟶ Y) [Flat f.left] (a : a3i_ChowTotal Y.left)
    (ha : a ∈ chowPiece Y.left (p : ℤ)) :
    flat X Y f a ∈ chowPiece X.left (p : ℤ) ∧
    realize X p (flat X Y f a) = homPullback f (2 * p) (realize Y p a) :=
  flat_pullback_realization_aux X Y nX nY p hX hY hpX hpY f a ha

example := flat_pullback_realization_example

/-- Graded prerequisite `chow_projection_formula` for correspondence actions and composition.
Source: Fulton Proposition 8.1.1. -/
theorem chow_projection_formula (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (Y : Over (Spec ↧ℂ)) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (hp : p ≤ nX) (hq : q ≤ nY)
    (k : ℕ) (hk : k ≤ nY) (hkdeg : p + nY = k + nX) (hs : k + q ≤ nY)
    (f : X ⟶ Y) [IsProper f.left] [Flat f.left]
    (a : a3i_ChowTotal X.left) (b : a3i_ChowTotal Y.left)
    (ha : a ∈ chowPiece X.left (p : ℤ)) (hb : b ∈ chowPiece Y.left (q : ℤ)) :
    push X Y f (a3i_chowMul X.left a (flat X Y f b)) =
      a3i_chowMul Y.left (push X Y f a) b :=
  chow_projection_formula_aux X Y nX nY p q hX hY hp hq k hk hkdeg hs f a b ha hb

example := chow_projection_formula_example

/-- Graded prerequisite `chow_flat_base_change` for correspondence actions and composition.
Source: Fulton Proposition 1.7. -/
theorem chow_flat_base_change (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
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
    flat Y' Y g (push X Y f a) = push X' Y' f' (flat X' X g' a) :=
  chow_flat_base_change_aux X Y X' Y' nX nY nX' nY' p q hX hY hX' hY' hp hp' hq hq' hd hd' f g g' f' hsq a ha

example := chow_flat_base_change_example

end HodgeLean.Foundations.Motives
