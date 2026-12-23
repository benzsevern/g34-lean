module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodUniversalFamily

@[expose] public section

/-! # The universal family and integral period fibres for G34 -/
noncomputable section
set_option maxRecDepth 2000
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program

/-- The O1 family with its original integral period-fibre construction.
Source: van Geemen, LNM 1594, §§5.4--5.11; G34 v1.5, Theorem 6.2. -/
def boundary_g34_universalFamily : wtr_UniversalFamily 4 1 :=
  Classical.choose weil_period_eightfold_family

/-- The selected family retains O1's fibre function, hence its markings.
Source: van Geemen, LNM 1594, §§5.4--5.11. -/
theorem boundary_g34_universalFamily_fibres :
    boundary_g34_universalFamily.univ = weil_period_fibre 3 1 (by norm_num) :=
  Classical.choose_spec weil_period_eightfold_family

#print axioms boundary_g34_universalFamily
#print axioms boundary_g34_universalFamily_fibres
end HodgeLean.Foundations.Program
