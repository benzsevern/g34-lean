module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingRetainedPeriodComparisonProofs

@[expose] public section

noncomputable section
open Set Topology HodgeLean.Papers HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

local notation "Slit" e =>
  marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e)

/-! The retained marking gives the integral period action and polarization comparison
on each slit fibre. -/

set_option maxHeartbeats 400000 in
/-- Compare the transported and selected retained covers at a slit parameter.
Source: `markedPlumbing_simultaneousConjugacy` and
`RetainedCoverPeriodPolarization.period_comparison_of_punctured`. -/
theorem markedPlumbing_retainedPeriodComparison (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j)
    (t : ↥(Slit e)) :
    let F := markedPlumbingTransportedFamily e he t
    let D := markedPlumbingSelectedCover e he t
    ∃ E : F.C ≃ₜ D.C,
      (∀ x, D.map (E x) = F.map x) ∧
      (∀ g x, retainedCoverPeriodMark (C := F) (D := D) E (curvePeriodLinearAction F g x) =
        curvePeriodAction D g (retainedCoverPeriodMark (C := F) (D := D) E x)) ∧
      ∀ (Q : LinearMap.BilinForm ℤ (b3_periodLattice ℂ F.C))
        (R : LinearMap.BilinForm ℤ (b3_periodLattice ℂ D.C)),
        b3_IsIntersectionForm ℂ Q → b3_IsIntersectionForm ℂ R →
        ∀ x y, R (retainedCoverPeriodMark (C := F) (D := D) E x)
          (retainedCoverPeriodMark (C := F) (D := D) E y) = Q x y :=
  markedPlumbing_retainedPeriodComparison_aux e he t

example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (t : ↥(Slit e)) :=
  markedPlumbing_retainedPeriodComparison e he t

end HodgeLean.Foundations.Program.G34Native
