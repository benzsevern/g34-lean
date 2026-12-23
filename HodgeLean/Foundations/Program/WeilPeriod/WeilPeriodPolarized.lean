module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodSignature
public import HodgeLean.Foundations.Program.WeilPeriod.WeilMarkedRosati
public import HodgeLean.Foundations.Program.WeilPeriod.WeilMarkedPositive
public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodFibrePolarization

@[expose] public section

/-! Polarized Weil membership before imposing the Hermitian discriminant. -/
noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program

/-- Every balanced period fibre retains its original positive polarization and dual action.
Source: van Geemen, LNM 1594, §§5.7–5.11; Birkenhake–Lange, §§9.4–9.6. -/
theorem weil_period_polarized (m : ℕ) (q : ℚ) (hq : 0 < q)
    (τ : wtr_Domain (m + 1)) :
    wtr_PolarizedWeil (m + 1) (weil_period_fibre m q hq τ) := by
  refine ⟨weil_period_fibre_dimension m q hq τ,
    (weil_period_signature m q hq τ).2.2,
    weil_period_fibre_nondegenerate m q hq τ, ?_, ?_⟩
  · unfold weil_period_fibre
    apply weil_marked_rosati_model
    exact weil_period_E_omega _
  · unfold weil_period_fibre
    apply weil_marked_positive

#print axioms weil_period_polarized
end HodgeLean.Foundations.Program
