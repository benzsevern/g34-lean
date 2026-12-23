module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodCoverage
public import HodgeLean.Foundations.Program.WeilPeriod.WeilFamilyFromMarkings

@[expose] public section

noncomputable section
set_option maxRecDepth 8000
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.HermitianForm
namespace HodgeLean.Foundations.Program

set_option maxHeartbeats 400000 in
/-- The shared retained period construction gives a universal family in every positive balanced rank.
Source: van Geemen, LNM 1594, §§5.4–5.11; Landherr 1936, 245–248. -/
theorem weil_period_universal_family (m : ℕ) (q : ℚˣ) (hq : 0 < (q : ℚ)) :
    ∃ F : wtr_UniversalFamily (m+1)
      (((-1 : ℚˣ) ^ (m+1) * q : ℚˣ) :
        ℚˣ ⧸ normSubgroup (QuadraticAlgebra ℚ (-3) 0)),
      F.univ = weil_period_fibre m q hq := by
  exact weil_family_from_markings _ (weil_period_member m q hq)
    (weil_period_coverage m q hq)

set_option maxHeartbeats 400000 in
/-- The split signature-(4,4) family required by the G34 quasi-inverse construction.
Source: G34, §12; van Geemen, LNM 1594, §§5.4–5.11. -/
theorem weil_period_eightfold_family :
    ∃ F : wtr_UniversalFamily 4 1,
      F.univ = weil_period_fibre 3 1 (by norm_num) := by
  have h := weil_period_universal_family 3 1 (by norm_num)
  have hu : (-1 : ℚˣ)^4 * 1 = 1 := by
    apply Units.ext
    norm_num
  rw [hu] at h
  exact h

#print axioms weil_period_universal_family
#print axioms weil_period_eightfold_family

end HodgeLean.Foundations.Program
