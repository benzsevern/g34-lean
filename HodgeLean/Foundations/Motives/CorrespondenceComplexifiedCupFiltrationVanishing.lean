module

public import HodgeLean.Foundations.Motives.CorrespondenceRetainedCupComplexification
public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicProductFiltrationVanishing
public import HodgeLean.Adapters.BettiDeRham

@[expose] public section

/-! # Vanishing of actual complexified cups above the form dimension
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Complexified rational cups vanish when the two actual de Rham filtration bounds exceed dimension. -/
theorem complexifiedCup_eq_zero_of_deRhamFiltration (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (r s n m k : ℕ) (h : n + m = k)
    (a : ℂ ⊗[ℚ] HQ X n) (b : ℂ ⊗[ℚ] HQ X m)
    (ha : bettiDeRhamHQ X n a ∈ hodgeFiltrationComplexSubmodule X (r : ℤ) (n : ℤ))
    (hb : bettiDeRhamHQ X m b ∈ hodgeFiltrationComplexSubmodule X (s : ℤ) (m : ℤ))
    (hd : TopologicalSpace.dim X.left < r + s) : (cupProductOf X).cupC h a b = 0 := by
  subst k
  apply spec_injective_bettiDeRhamHQ X (n + m)
  exact (retainedCup_complexified_deRham_product X n m a b).trans
    ((holomorphicHypercohomologyProduct_eq_zero_of_filtration X r s n m _ _ ha hb hd).trans
      (map_zero (bettiDeRhamHQ X (n + m))).symm)

end HodgeLean.Foundations.Motives
