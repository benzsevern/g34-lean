module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodFibres
public import HodgeLean.Foundations.Program.WeilPeriod.WeilMarkedTorusPolarization

@[expose] public section

/-! Nondegeneracy of the retained polarization on the parameterized fibres. -/
noncomputable section
set_option maxRecDepth 8000
open TopologicalSpace HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Symplectic HodgeLean.Papers
namespace HodgeLean.Foundations.Program

/-- The parameterized fibre retains a nondegenerate polarization class.
Source: Birkenhake–Lange, §§1.3, 2.2 and Theorem 4.5.1. -/
theorem weil_period_fibre_nondegenerate (m : ℕ) (q : ℚ) (hq : 0 < q)
    (τ : wtr_Domain (m + 1)) :
    IsNondegenerate (polarizationVec (torusCohomology_cupProductOf
      (weil_period_fibre m q hq τ).X) (weil_period_fibre m q hq τ).pol) := by
  unfold weil_period_fibre
  apply weil_marked_torus_nondegenerate

#print axioms weil_period_fibre_nondegenerate
end HodgeLean.Foundations.Program
