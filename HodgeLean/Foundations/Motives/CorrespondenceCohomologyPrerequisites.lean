module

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
public import HodgeLean.Foundations.Motives.CorrespondencePerfectPairingProof
public import HodgeLean.Foundations.Motives.CorrespondenceProperIso
public import HodgeLean.Foundations.Motives.CorrespondenceConstantProper
public import HodgeLean.Foundations.Motives.CorrespondenceProperPrimeAssembly
public import HodgeLean.Foundations.Motives.CorrespondenceIntersectionAssembly

@[expose] public section

/-! # Pairing, intersection and proper realization prerequisites
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Graded prerequisite `perfect_complementary_pairing` for correspondence actions and composition.
Source: Hatcher, Algebraic Topology, §3.3, Poincaré duality. -/
theorem perfect_complementary_pairing_aux (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n p q : ℕ) (hX : TopologicalSpace.dim X.left = n) (hd : p + q = n) :
    ∀ l : HQ X (2 * q) →ₗ[ℚ] ℚ, ∃! a : HQ X (2 * p),
      ∀ b : HQ X (2 * q), pairing X n p q hd a b = l b := by
  exact perfect_pairing_projective X n p q hX hd

example := perfect_complementary_pairing_example

/-- Graded prerequisite `chow_multiplication_realization` for correspondence actions and composition.
Source: Fulton §§8.3, 19.1. -/
theorem chow_multiplication_realization_aux (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n p q : ℕ) (hX : TopologicalSpace.dim X.left = n) (hpq : p + q ≤ n)
    (a b : a3i_ChowTotal X.left)
    (ha : a ∈ chowPiece X.left (p : ℤ)) (hb : b ∈ chowPiece X.left (q : ℤ)) :
    a3i_chowMul X.left a b ∈ chowPiece X.left ((p + q : ℕ) : ℤ) ∧
    realize X (p + q) (a3i_chowMul X.left a b) =
      (cupProductOf X).cup (by omega) (realize X p a) (realize X q b) := by
  constructor
  · exact chowMul_mem_piece X p q a b ha hb
  · by_cases hp0 : p = 0
    · subst p
      exact chowMul_realize_zero_left_indexed X q (0 + q)
        (Nat.zero_add q).symm (by omega) a b ha
    · by_cases hq0 : q = 0
      · subst q
        simpa only [Nat.add_zero, Nat.mul_zero] using
          chowMul_realize_zero_right X p a b hb
      · exact chowMul_realize_from_prime_intersection X p q a b ha hb

example := chow_multiplication_realization_example

/-- Graded prerequisite `proper_pushforward_gysin` for correspondence actions and composition.
Source: Fulton §§1.4, 19.1. -/
theorem proper_pushforward_gysin_aux (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (Y : Over (Spec ↧ℂ)) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (hp : p ≤ nX) (hq : q ≤ nY)
    (hd : p + nY = q + nX)
    (f : X ⟶ Y) [IsProper f.left]
    (a : a3i_ChowTotal X.left) (ha : a ∈ chowPiece X.left (p : ℤ)) :
    push X Y f a ∈ chowPiece Y.left (q : ℤ) ∧
    realize Y q (push X Y f a) = gysin f nX nY p q hq hd (realize X p a) := by
  constructor
  · exact push_mem_piece X Y nX nY p q hX hY hp hq hd f a ha
  · by_cases htop : p = nX
    · have hqtop : q = nY := by omega
      subst p
      subst q
      exact proper_realize_top (X := X) (Y := Y) nX nY hX hY f a ha
    · by_cases hf : IsIso f
      · letI := hf
        exact proper_realize_iso f nX nY p q hX hY hp hq hd a ha
      · by_cases hc : ∃ (t : X ⟶ ccm16_point) (s : ccm16_point ⟶ Y), f = t ≫ s
        · rcases hc with ⟨t, s, rfl⟩
          exact proper_realize_through_point t s nX nY p q hX hY (by omega) hq hd a ha
        · exact proper_realize_from_prime_trace X Y nX nY p q hX hY hp hq hd f a ha

example := proper_pushforward_gysin_example

end HodgeLean.Foundations.Motives
