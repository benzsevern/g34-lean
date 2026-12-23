module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingPeriodComparisonDefs
public import HodgeLean.Foundations.Program.G34Native.RetainedCoverPeriodPolarization

@[expose] public section

noncomputable section
open Set Topology HodgeLean.Papers HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

local notation "Slit" e =>
  marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e)

set_option maxHeartbeats 400000 in
theorem markedPlumbing_retainedPeriodComparison_aux (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j)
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
          (retainedCoverPeriodMark (C := F) (D := D) E y) = Q x y := by
  let h := (marked_plumbing_transport_isomorphic_iff_simultaneous_conjugacy e he).mpr
    (markedPlumbing_simultaneousConjugacy e he)
  exact RetainedCoverPeriodPolarization.period_comparison_of_punctured
    (markedPlumbingTransportedFamily e he t) (markedPlumbingSelectedCover e he t) (h t)

end HodgeLean.Foundations.Program.G34Native
