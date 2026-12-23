module

public import HodgeLean.Foundations.Motives.CorrespondenceDefs
public import HodgeLean.RealDefs.TopDegreeRank

@[expose] public section

/-! # Hodge membership above the geometric dimension
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Every even class above the geometric dimension is zero. -/
theorem even_class_eq_zero_above_dimension (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : ℕ) (hp : TopologicalSpace.dim X.left < p) (a : HQ X (2 * p)) : a = 0 := by
  letI : Subsingleton (HQ X (2 * p)) :=
    j5d_subsingleton_HQ_of_lt X (TopologicalSpace.dim X.left) (by omega)
  exact Subsingleton.elim _ _

/-- The vanishing above dimension gives membership in the actual Hodge subspace. -/
theorem even_class_mem_hodge_above_dimension (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : ℕ) (hp : TopologicalSpace.dim X.left < p) (a : HQ X (2 * p)) :
    a ∈ Hdg^p(X; ℚ) := by
  rw [even_class_eq_zero_above_dimension X p hp a]
  exact (Hdg^p(X; ℚ)).zero_mem

end HodgeLean.Foundations.Motives
