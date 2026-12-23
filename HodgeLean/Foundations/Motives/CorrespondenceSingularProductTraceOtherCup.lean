module

public import HodgeLean.Foundations.Motives.CorrespondenceProductKunnethDegreeTransport
public import HodgeLean.Foundations.Motives.CorrespondenceSingularProductTraceDegrees

@[expose] public section

/-! # Original product trace on projection cups outside the selected degree
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
open scoped TensorProduct DirectSum
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Actual ordered projection cups outside the selected first-factor degree
have zero product trace with the original total-degree equality.
Source: Hatcher, Algebraic Topology, §3.2. -/
theorem singularProductTrace_projection_cup_other_degree (X Y : TopCat.{0})
    (hX : ∀ i : ℕ, Module.Finite ℚ (Cohomology ℚ X i)) (d k i j : ℕ)
    (τ : Cohomology ℚ X d →ₗ[ℚ] ℚ) (h : i + j = d + k) (hi : i ≠ d)
    (a : Cohomology ℚ X i) (b : Cohomology ℚ Y j) :
    singularProductTrace X Y hX d k τ
      (cup (TopCat.of (X × Y)) h
        (cohomologyMap ℚ i (productFirst X Y) a)
        (cohomologyMap ℚ j (productSecond X Y) b)) = 0 := by
  rw [← rationalProductCohomologyEquiv_tmul_degree X Y hX i j (d + k) h]
  exact singularProductTrace_other_degree X Y hX d k τ
    ⟨(i, j), Finset.mem_antidiagonal.mpr h⟩ hi (a ⊗ₜ[ℚ] b)

end HodgeLean.Foundations.Motives
