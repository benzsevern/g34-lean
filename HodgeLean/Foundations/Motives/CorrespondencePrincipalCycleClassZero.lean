module

public import HodgeLean.Foundations.Motives.CorrespondenceComponentBoundaryClass

@[expose] public section

/-! # Vanishing of actual principal cycle classes
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.Foundations HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- A principal cycle of a nonzero rational function has zero actual
rational sheaf cycle class in every codimension. -/
theorem principal_cycle_class_zero
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : ℕ) (w : X.left) (φ : (cycleComponent X.left w).functionField) (hφ : φ ≠ 0) :
    ccm3_cycleClass X p (a2_principalCycle X.left ℚ w φ) = 0 := by
  letI : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  letI : IsNoetherian X.left := ⟨⟩
  obtain ⟨Z, hZ, hbd⟩ := principal_mem_complex_dominant_boundary X w φ hφ
  rw [← hbd]
  unfold a3k_bd
  change cycleClassAddHom X p (∑ y ∈ (a3m_support_finite Z).toFinset, _) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro y hy
  have hyZ : Z y ≠ 0 := (Set.Finite.mem_toFinset _).mp hy
  change ccm3_cycleClass X p (a3m_smul (Z y) (a3k_piece X y)) = 0
  unfold a3m_smul
  rw [(ccm6_cycleClass_linear_aux X p (Z y) (a3k_piece X y) 0).2,
    component_boundary_class_zero X y (hZ y hyZ) p inferInstance, smul_zero]

#print axioms principal_cycle_class_zero
end HodgeLean.Foundations.Motives
