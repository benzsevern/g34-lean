module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularProductTraceDegree

@[expose] public section

/-! # Zero product trace in other degrees after specified transport
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The specified total-degree transport retains zero trace on actual
projection cups outside the selected first-factor degree.
Source: Hatcher, Algebraic Topology, §3.2. -/
theorem singularProductTraceDegree_projection_cup_other_degree (X Y : TopCat.{0})
    (hX : ∀ r : ℕ, Module.Finite ℚ (Cohomology ℚ X r))
    (d k n : ℕ) (hd : d + k = n) (τ : Cohomology ℚ X d →ₗ[ℚ] ℚ)
    (i j : ℕ) (h : i + j = n) (hi : i ≠ d)
    (a : Cohomology ℚ X i) (b : Cohomology ℚ Y j) :
    singularProductTraceDegree X Y hX d k n hd τ
      (cup (TopCat.of (X × Y)) h
        (cohomologyMap ℚ i (productFirst X Y) a)
        (cohomologyMap ℚ j (productSecond X Y) b)) = 0 := by
  subst n
  exact singularProductTrace_projection_cup_other_degree X Y hX d k i j τ h hi a b

end HodgeLean.Foundations.Motives
