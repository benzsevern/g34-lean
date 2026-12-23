module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.RetainedCoverComparison
import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cIntersection

@[expose] public section

noncomputable section
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

-- Recover nonconstancy at every branch count, including zero.
example {G : Type} [Group G] {n : ℕ} (F : GaloisCurveCover G n) :
    ∃ p q, F.map p ≠ F.map q := by
  obtain ⟨p, hp⟩ := F.surjective ((0 : ℂ) : OnePoint ℂ)
  obtain ⟨q, hq⟩ := F.surjective OnePoint.infty
  exact ⟨p, q, fun heq ↦ OnePoint.coe_ne_infty 0 (hp.symm.trans (heq.trans hq))⟩

set_option maxHeartbeats 400000 in
theorem retainedCoverPeriodPolarization_aux
    {G : Type} [Group G] {n : ℕ}
    (F D : GaloisCurveCover G n) (E : F.C ≃ₜ D.C)
    (hbase : ∀ x, D.map (E x) = F.map x)
    (Q : LinearMap.BilinForm ℤ (b3_periodLattice ℂ F.C))
    (R : LinearMap.BilinForm ℤ (b3_periodLattice ℂ D.C))
    (hQ : b3_IsIntersectionForm ℂ Q) (hR : b3_IsIntersectionForm ℂ R)
    (x y : b3_periodLattice ℂ F.C) :
    R (retainedCoverPeriodMark (C := F) (D := D) E x)
      (retainedCoverPeriodMark (C := F) (D := D) E y) = Q x y := by
  obtain ⟨p, hp⟩ := F.surjective ((0 : ℂ) : OnePoint ℂ)
  obtain ⟨q, hq⟩ := F.surjective OnePoint.infty
  have hnc : ∃ p q, F.map p ≠ F.map q :=
    ⟨p, q, fun heq ↦ OnePoint.coe_ne_infty 0 (hp.symm.trans (heq.trans hq))⟩
  let P := (b6m_period_comparison F.C).choose
  let S := (b6m_period_comparison D.C).choose
  obtain ⟨u, rfl⟩ := P.surjective x
  obtain ⟨v, rfl⟩ := P.surjective y
  change R (S (b6m_H1Equiv E (P.symm (P u))))
    (S (b6m_H1Equiv E (P.symm (P v)))) = Q (P u) (P v)
  rw [P.symm_apply_apply, P.symm_apply_apply]
  letI : ChartedSpace ℂ (OnePoint ℂ) := b4cov_sphChartedSpace
  letI := b4cov_sph_isManifold
  exact b6m_intersection_same_filling F.map D.map F.holomorphic_map D.holomorphic_map
    hnc E hbase P.toLinearMap (b6m_period_comparison F.C).choose_spec
    S.toLinearMap (b6m_period_comparison D.C).choose_spec Q hQ R hR u v

end HodgeLean.Foundations.Program.G34Native
