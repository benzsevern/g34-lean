module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularProductTraceOtherCup

@[expose] public section

/-! # Actual product trace with specified total-degree transport
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives

/-- The original product trace, retaining an explicit total-degree equality.
Source: Hatcher, Algebraic Topology, §3.2. -/
def singularProductTraceDegree (X Y : TopCat.{0})
    (hX : ∀ i : ℕ, Module.Finite ℚ (Cohomology ℚ X i))
    (d k n : ℕ) (h : d + k = n) (τ : Cohomology ℚ X d →ₗ[ℚ] ℚ) :
    Cohomology ℚ (TopCat.of (X × Y)) n →ₗ[ℚ] Cohomology ℚ Y k := by
  subst n
  exact singularProductTrace X Y hX d k τ

end HodgeLean.Foundations.Motives
