module

public import HodgeLean.Foundations.Program.CompensationAssemblyFinalMembership
public import HodgeLean.Foundations.Program.CompensationAssemblySpan2
public import HodgeLean.Foundations.Program.CompensationAssembly
public import HodgeLean.Foundations.Program.CompensationAssemblyFinalCoordinates
public import HodgeLean.Foundations.Program.CompensationAssemblyFinalTensor

@[expose] public section

/-! Algebraic spans for the surface cup and the normalized projection. -/
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
attribute [local instance 100] LieRing.ofAssociativeRing
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Papers
open HodgeLean.Foundations.Symplectic ComplexConjugate
attribute [local irreducible] cupProductOf algebraicCycleClassSpan
namespace HodgeLean.Foundations.Program

theorem cqa_cup_span_mem (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (hM : CycleClassMultiplicative (cupProductOf X)) (p q : ℕ)
    (h : 2 * p + 2 * q = 2 * (p + q))
    (a : HQ X (2 * p)) (b : HQ X (2 * q))
    (ha : a ∈ algebraicCycleClassSpan X p) (hb : b ∈ algebraicCycleClassSpan X q) :
    (cupProductOf X).cup h a b ∈ algebraicCycleClassSpan X (p + q) := by
  exact hM.mem h a b ha hb

theorem cqa_cup_span_mem_fixed (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (hM : CycleClassMultiplicative (cupProductOf X)) (a : HQ X 8) (b : HQ X 2)
    (ha : a ∈ algebraicCycleClassSpan X 4) (hb : b ∈ algebraicCycleClassSpan X 1) :
    (cupProductOf X).cup (show 8 + 2 = 10 from rfl) a b ∈ algebraicCycleClassSpan X 5 := by
  have h := cqa_cup_span_mem X hM 4 1
  simp only [show (2 : ℕ) * 4 = 8 from rfl, show (2 : ℕ) * 1 = 2 from rfl,
    show (4 : ℕ) + 1 = 5 from rfl, show (8 : ℕ) + 2 = 10 from rfl,
    show (2 : ℕ) * 5 = 10 from rfl] at h
  exact h True.intro a b ha hb

/-- Multiplication by the pulled-back algebraic surface divisor preserves the algebraic span.
Source: Fulton, Intersection Theory, second edition, Chapter 8 and Corollary 19.2;
Kleiman, Compositio Math. 28 (1974), Theorem 2. -/
theorem cqa_cup_surface_algebraic (A Y : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (ξ : HQ (A ⊗ Y) 8) (y : HQ Y 2)
    (hξ : ξ ∈ algebraicCycleClassSpan (A ⊗ Y) 4)
    (hy : y ∈ algebraicCycleClassSpan Y 1) :
    (cupProductOf (A ⊗ Y)).cup (show 8 + 2 = 10 from rfl) ξ (homPullback (snd A Y) 2 y) ∈
      algebraicCycleClassSpan (A ⊗ Y) 5 := by
  letI : Smooth (snd A Y).left := cq_projection_smooth A Y
  have hpb : homPullback (snd A Y) 2 y ∈ algebraicCycleClassSpan (A ⊗ Y) 1 :=
    cq_smooth_pullback_span (snd A Y) 1 (Submodule.mem_map_of_mem hy)
  have hM : CycleClassMultiplicative (cupProductOf (A ⊗ Y)) :=
    hc9k_cycleClassMultiplicative (A ⊗ Y)
  exact cqa_cup_span_mem_fixed (A ⊗ Y) hM ξ (homPullback (snd A Y) 2 y) hξ hpb


end HodgeLean.Foundations.Program
