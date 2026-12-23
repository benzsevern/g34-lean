module

public import HodgeLean.Foundations.Motives.CorrespondenceDefs

@[expose] public section

/-! # Proper pushforward on the total quotient
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- The additive map on cycles underlying proper pushforward. -/
def cyclePushHom {X Y : Scheme} (f : X ⟶ Y) [QuasiCompact f] :
    AlgebraicCycle X ℚ →+ AlgebraicCycle Y ℚ where
  toFun := a1p_pushforward f
  map_zero' := by
    have h := a1p_pushforward_add f (0 : AlgebraicCycle X ℚ) 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  map_add' := a1p_pushforward_add f

/-- Proper pushforward respects equality in the total quotient. -/
theorem cyclePush_quotient_eq {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [IsProper f.left] (a b : AlgebraicCycle X.left ℚ)
    (h : cycleQuotient X.left a = cycleQuotient X.left b) :
    cycleQuotient Y.left (a1p_pushforward f.left a) =
      cycleQuotient Y.left (a1p_pushforward f.left b) := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  have hr := QuotientAddGroup.eq_iff_sub_mem.mp h
  have hs := a3o_pushforward_ratAll f (a - b) hr
  change cyclePushHom f.left (a - b) ∈ a3i_ratAll Y.left at hs
  rw [map_sub] at hs
  exact hs

/-- The selected representative gives the same proper pushforward as the input cycle. -/
theorem push_cycleQuotient {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [IsProper f.left] (a : AlgebraicCycle X.left ℚ) :
    push X Y f (cycleQuotient X.left a) =
      cycleQuotient Y.left (a1p_pushforward f.left a) := by
  apply cyclePush_quotient_eq f
  exact Quotient.out_eq _

end HodgeLean.Foundations.Motives
