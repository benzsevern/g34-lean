module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularProductTraceDegree

@[expose] public section

/-! # Actual product trace on projection cups with explicit degree transport
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The selected projection cup retains its original trace coefficient after
specified total-degree transport.
Source: Hatcher, Algebraic Topology, §3.2. -/
theorem singularProductTraceDegree_projection_cup (X Y : TopCat.{0})
    (hX : ∀ i : ℕ, Module.Finite ℚ (Cohomology ℚ X i))
    (d k n : ℕ) (h : d + k = n) (τ : Cohomology ℚ X d →ₗ[ℚ] ℚ)
    (a : Cohomology ℚ X d) (b : Cohomology ℚ Y k) :
    singularProductTraceDegree X Y hX d k n h τ
      (cup (TopCat.of (X × Y)) h
        (cohomologyMap ℚ d (productFirst X Y) a)
        (cohomologyMap ℚ k (productSecond X Y) b)) = τ a • b := by
  subst n
  exact singularProductTrace_projection_cup X Y hX d k τ a b

end HodgeLean.Foundations.Motives
