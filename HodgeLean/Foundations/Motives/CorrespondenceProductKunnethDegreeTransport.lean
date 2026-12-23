module

public import HodgeLean.Foundations.Library.Singular.RationalProductCup

@[expose] public section

/-! # Original Kunneth cup comparison with specified total-degree transport
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
open scoped TensorProduct DirectSum
namespace HodgeLean.Foundations.Motives

/-- The original Kunneth pure tensor retains the specified equality of total
cohomological degrees in the actual ordered projection cup.
Source: Hatcher, Algebraic Topology, §3.2. -/
theorem rationalProductCohomologyEquiv_tmul_degree (X Y : TopCat.{0})
    (hX : ∀ r : ℕ, Module.Finite ℚ (Cohomology ℚ X r))
    (i j n : ℕ) (h : i + j = n) (a : Cohomology ℚ X i) (b : Cohomology ℚ Y j) :
    rationalProductCohomologyEquiv X Y hX n
      (DirectSum.lof ℚ (tensorDegreeIndex n)
        (fun t => Cohomology ℚ X t.1.1 ⊗[ℚ] Cohomology ℚ Y t.1.2)
        ⟨(i, j), Finset.mem_antidiagonal.mpr h⟩ (a ⊗ₜ[ℚ] b)) =
      cup (TopCat.of (X × Y)) h
        (cohomologyMap ℚ i (productFirst X Y) a)
        (cohomologyMap ℚ j (productSecond X Y) b) := by
  subst n
  exact rationalProductCohomologyEquiv_tmul X Y hX i j a b

end HodgeLean.Foundations.Motives
