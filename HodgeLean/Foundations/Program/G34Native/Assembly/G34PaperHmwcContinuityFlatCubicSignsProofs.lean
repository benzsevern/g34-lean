module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityDefs

/-! # Local constancy of the HMWC cubic signs -/

public section

open HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuityFlatCubicSignsProofs

open BoundaryPeriodTorus G34PaperHmwcContinuity

local notation "B" => wtr_Domain 4
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "Q" => weil_period_E (weil_period_diag 3 1)

private theorem graphFactor_at_neg_halfPeriod (m : B) (l : Λ) :
    graphPolarizationFactor m l (-((2 : ℂ)⁻¹ • graphPeriodShift m l)) = (b5_chi Λ Q l : ℂ) := by
  simp only [graphPolarizationFactor, neg_add_cancel, map_zero, mul_zero,
    Complex.exp_zero, mul_one]

/-- At each negative half-period the cubic factor is the cube of the fixed semicharacter. -/
theorem graphCubicSigns_isLocallyConstant : FlatCubicSigns := by
  apply IsLocallyConstant.of_constant
  intro m m'
  funext l
  simp only [graphFactor_at_neg_halfPeriod]

#print axioms graphCubicSigns_isLocallyConstant

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuityFlatCubicSignsProofs
