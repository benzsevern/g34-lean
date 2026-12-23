module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularProductTrace

@[expose] public section

/-! # Actual product trace on the original ordered projection cup
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
open scoped TensorProduct DirectSum
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original product trace evaluates an ordered projection cup by the
specified trace of its first factor, with its original rational coefficient.
Source: Hatcher, Algebraic Topology, §3.2. -/
theorem singularProductTrace_projection_cup (X Y : TopCat.{0})
    (hX : ∀ i : ℕ, Module.Finite ℚ (Cohomology ℚ X i)) (d k : ℕ)
    (τ : Cohomology ℚ X d →ₗ[ℚ] ℚ) (a : Cohomology ℚ X d) (b : Cohomology ℚ Y k) :
    singularProductTrace X Y hX d k τ
      (cup (TopCat.of (X × Y)) rfl
        (cohomologyMap ℚ d (productFirst X Y) a)
        (cohomologyMap ℚ k (productSecond X Y) b)) = τ a • b := by
  classical
  rw [← rationalProductCohomologyEquiv_tmul X Y hX d k a b]
  unfold singularProductTrace
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    DirectSum.component.lof_self, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul]

end HodgeLean.Foundations.Motives
