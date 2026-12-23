module

public import HodgeLean.Foundations.Motives.CorrespondenceHodgeFiltrationAboveDimension
public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicHypercohomologyProductFiltration

@[expose] public section

/-! # Vanishing of actual holomorphic products above the form dimension
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Actual holomorphic products vanish when the two filtration bounds exceed the complex dimension. -/
theorem holomorphicHypercohomologyProduct_eq_zero_of_filtration (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] (p q n m : ℕ)
    (a : ℍ^(n : ℤ)(X; Ω•(X))) (b : ℍ^(m : ℤ)(X; Ω•(X)))
    (ha : a ∈ hodgeFiltrationComplexSubmodule X (p : ℤ) (n : ℤ))
    (hb : b ∈ hodgeFiltrationComplexSubmodule X (q : ℤ) (m : ℤ))
    (hd : TopologicalSpace.dim X.left < p + q) :
    holomorphicHypercohomologyProduct X n m a b = 0 := by
  have hm := holomorphicHypercohomologyProduct_mem_hodgeFiltration X p q n m a b ha hb
  have hz := hodgeFiltration_eq_bot_above_dimension X ((p + q : ℕ) : ℤ)
    ((n + m : ℕ) : ℤ) (by exact_mod_cast hd)
  rw [hz] at hm
  exact (Submodule.mem_bot ℂ).mp hm

end HodgeLean.Foundations.Motives
