module

public import HodgeLean.Adapters.BettiDeRham
public import HodgeLean.Foundations.Motives.CorrespondenceRationalHodgeFiltration

@[expose] public section

/-! # The zero cutoff in the literal de Rham filtration
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Every complexified Betti class lies in the zero filtration step. -/
theorem complexified_class_mem_filtration_zero (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (i : ℕ) (a : ℂ ⊗[ℚ] HQ X i) :
    bettiDeRhamHQ X i a ∈ hodgeFiltrationComplexSubmodule X 0 (i : ℤ) := by
  rw [hodgeFiltration_eq_top_of_nonpos X (by omega : (0 : ℤ) ≤ 0)]
  exact Submodule.mem_top

/-- Rational classes have the zero filtration bound without a degree restriction. -/
theorem rational_class_mem_filtration_zero (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (i : ℕ) (a : HQ X i) :
    fieldToDeRhamCohomology ℚ X i a ∈ hodgeFiltrationComplexSubmodule X 0 (i : ℤ) := by
  rw [hodgeFiltration_eq_top_of_nonpos X (by omega : (0 : ℤ) ≤ 0)]
  exact Submodule.mem_top

#print axioms complexified_class_mem_filtration_zero
#print axioms rational_class_mem_filtration_zero
end HodgeLean.Foundations.Motives
