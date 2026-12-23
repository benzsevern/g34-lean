module

public import HodgeLean.Foundations.Motives.CorrespondenceDegreeZero

@[expose] public section

/-! # Fundamental cycle realization for actual product trace
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- The generic fundamental cycle defines a codimension-zero Chow class. -/
theorem fundamental_cycle_mem_piece (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    cycleQuotient X.left (a3i_fundamental X.left) ∈ chowPiece X.left (0 : ℤ) := by
  classical
  simp only [chowPiece, le_refl, ↓reduceIte, Int.toNat_zero]
  refine AddSubgroup.mem_map.mpr ⟨_, ?_, rfl⟩
  intro x hx
  have he : x = genericPoint X.left := by
    by_contra hn
    apply hx
    simp only [a3i_fundamental, Function.locallyFinsuppWithin.single_apply, hn, ite_false]
  subst x
  exact coheight_genericPoint X.left

end HodgeLean.Foundations.Motives
