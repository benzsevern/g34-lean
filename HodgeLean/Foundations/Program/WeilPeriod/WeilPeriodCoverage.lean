module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilRationalPeriod
public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodRationalMarking

@[expose] public section

noncomputable section
set_option maxRecDepth 8000
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.HermitianForm
namespace HodgeLean.Foundations.Program

set_option maxHeartbeats 400000 in
/-- Every balanced member has a Hodge-compatible polarized marking from a retained period fibre.
Source: Landherr, Abh. Math. Sem. Hamburg 11 (1936), 245–248;
van Geemen, LNM 1594, §§5.7–5.11. -/
theorem weil_period_coverage (m : ℕ) (q : ℚˣ) (hq : 0 < (q : ℚ))
    (P : wtr_Variety (m+1))
    (hP : wtr_IsMember (m+1)
      (((-1 : ℚˣ) ^ (m+1) * q : ℚˣ) :
        ℚˣ ⧸ normSubgroup (QuadraticAlgebra ℚ (-3) 0)) P) :
    ∃ τ : wtr_Domain (m+1),
    ∃ e : HQ (weil_period_fibre m q hq τ).X 1 ≃ₗ[ℚ] HQ P.X 1,
      (∀ x, e ((weil_period_fibre m q hq τ).W.J x) = P.W.J (e x)) ∧
      (b60c_F (weil_period_fibre m q hq τ)).map (e.toLinearMap.baseChange ℂ) = b60c_F P ∧
      exteriorPower.map 2 e.toLinearMap
        (polarizationVec (torusCohomology_cupProductOf (weil_period_fibre m q hq τ).X)
          (weil_period_fibre m q hq τ).pol) =
        polarizationVec (torusCohomology_cupProductOf P.X) P.pol := by
  let υ : wtr_Domain (m+1) := ⟨0, wtr_zero_mem _⟩
  obtain ⟨e, hJ, hpol⟩ := weil_period_rational_marking m q hq υ P hP
  exact weil_period_of_rational_marking m q hq P hP.polarized υ e hJ hpol

#print axioms weil_period_coverage
end HodgeLean.Foundations.Program
