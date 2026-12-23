module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.RetainedCoverPeriodPolarizationProofs

@[expose] public section

noncomputable section
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

/-! Implication from a compact lift over the same nonconstant sphere projection
and normalized intersection forms to preservation of the period polarization. -/

/-- Compare the intersection forms in the integral period coordinates of the compact lift.
Source: `b6m_intersection_same_filling` and `retainedCoverPeriodMark`. -/
theorem retainedCoverPeriodPolarization
    {G : Type} [Group G] {n : ℕ}
    (F D : GaloisCurveCover G n) (E : F.C ≃ₜ D.C)
    (hbase : ∀ x, D.map (E x) = F.map x)
    (Q : LinearMap.BilinForm ℤ (b3_periodLattice ℂ F.C))
    (R : LinearMap.BilinForm ℤ (b3_periodLattice ℂ D.C))
    (hQ : b3_IsIntersectionForm ℂ Q) (hR : b3_IsIntersectionForm ℂ R)
    (x y : b3_periodLattice ℂ F.C) :
    R (retainedCoverPeriodMark (C := F) (D := D) E x)
      (retainedCoverPeriodMark (C := F) (D := D) E y) = Q x y :=
  retainedCoverPeriodPolarization_aux F D E hbase Q R hQ hR x y

-- The determinant pairing detects reversal on an integral symplectic block.
example :
    let q : ℤ × ℤ → ℤ × ℤ → ℤ := fun u v ↦ u.1 * v.2 - u.2 * v.1
    let shear : ℤ × ℤ → ℤ × ℤ := fun u ↦ (u.1 + 2 * u.2, u.2)
    let reverse : ℤ × ℤ → ℤ × ℤ := fun u ↦ (u.1, -u.2)
    q (shear (1, 2)) (shear (3, 1)) = -5 ∧ q (1, 2) (3, 1) = -5 ∧
      q (reverse (1, 2)) (reverse (3, 1)) = 5 := by decide

namespace RetainedCoverPeriodPolarization

set_option maxHeartbeats 400000 in
/-- Extend the punctured comparison and transport the integral period action and pairing.
Source: `compact_cover_extend_labelled`, `retainedCoverPeriodMark_action`, and
`retainedCoverPeriodPolarization`. -/
theorem period_comparison_of_punctured
    {G : Type} [Group G] [Fintype G]
    (F D : GaloisCurveCover G 20)
    (h : ∃ A : F.puncturedSurface ≃ₜ D.puncturedSurface,
      (∀ z, (D.puncturedMap (A z)).val = (F.puncturedMap z).val) ∧
      ∀ (g : G) z, A (g • z) = g • A z) :
    ∃ E : F.C ≃ₜ D.C,
      (∀ x, D.map (E x) = F.map x) ∧
      (∀ g x, retainedCoverPeriodMark (C := F) (D := D) E (curvePeriodLinearAction F g x) =
        curvePeriodAction D g (retainedCoverPeriodMark (C := F) (D := D) E x)) ∧
      ∀ (Q : LinearMap.BilinForm ℤ (b3_periodLattice ℂ F.C))
        (R : LinearMap.BilinForm ℤ (b3_periodLattice ℂ D.C)),
        b3_IsIntersectionForm ℂ Q → b3_IsIntersectionForm ℂ R →
        ∀ x y, R (retainedCoverPeriodMark (C := F) (D := D) E x)
          (retainedCoverPeriodMark (C := F) (D := D) E y) = Q x y := by
  obtain ⟨A, hbase, hdeck⟩ := h
  obtain ⟨E, ⟨_, hE, hG⟩, _⟩ := compact_cover_extend_labelled F D A hbase hdeck
  refine ⟨E, hE, retainedCoverPeriodMark_action (C := F) (D := D) E hG, ?_⟩
  intro Q R hQ hR x y
  exact retainedCoverPeriodPolarization F D E hE Q R hQ hR x y

end RetainedCoverPeriodPolarization

end HodgeLean.Foundations.Program.G34Native
