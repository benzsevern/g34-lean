module

public import HodgeLean.Foundations.Library.Singular.Cup

@[expose] public section

/-! # Indexed Alexander--Whitney multiplication
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Simplicial
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The existing Alexander--Whitney cochain product with an explicitly indexed output degree. -/
def singularCochainProductOf (R : Type) [CommRing R] (Y : TopCat.{0})
    {p q k : ℕ} (h : p + q = k) :
    Cochain R (TopCat.toSSet.obj Y) p →ₗ[R]
      Cochain R (TopCat.toSSet.obj Y) q →ₗ[R] Cochain R (TopCat.toSSet.obj Y) k := by
  subst k
  exact HodgeLean.Foundations.Singular.cupCochain Y p q

end HodgeLean.Foundations.Motives
