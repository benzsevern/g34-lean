module

public import HodgeLean.Foundations.Library.Singular.RationalProductCup

@[expose] public section

/-! # Actual rational product trace with an arbitrary finite cohomology factor
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
open scoped TensorProduct DirectSum
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Select the specified first-factor degree in the original singular
Kunneth comparison and apply the specified actual trace functional.
Source: Hatcher, Algebraic Topology, §3.2, the cohomology cross product. -/
def singularProductTrace (X Y : TopCat.{0})
    (hX : ∀ i : ℕ, Module.Finite ℚ (Cohomology ℚ X i)) (d k : ℕ)
    (τ : Cohomology ℚ X d →ₗ[ℚ] ℚ) :
    Cohomology ℚ (TopCat.of (X × Y)) (d + k) →ₗ[ℚ] Cohomology ℚ Y k :=
  let M := fun a : tensorDegreeIndex (d + k) =>
    Cohomology ℚ X a.1.1 ⊗[ℚ] Cohomology ℚ Y a.1.2
  let a : tensorDegreeIndex (d + k) := ⟨(d, k), Finset.mem_antidiagonal.mpr rfl⟩
  (TensorProduct.lid ℚ (Cohomology ℚ Y k)).toLinearMap.comp
    ((TensorProduct.map τ (LinearMap.id : Cohomology ℚ Y k →ₗ[ℚ] Cohomology ℚ Y k)).comp
      ((DirectSum.component ℚ _ M a).comp
        (rationalProductCohomologyEquiv X Y hX (d + k)).symm.toLinearMap))

example (X Y : TopCat.{0})
    (hX : ∀ i : ℕ, Module.Finite ℚ (Cohomology ℚ X i)) (d k : ℕ)
    (τ : Cohomology ℚ X d →ₗ[ℚ] ℚ) : singularProductTrace X Y hX d k τ 0 = 0 :=
  map_zero _

end HodgeLean.Foundations.Motives
