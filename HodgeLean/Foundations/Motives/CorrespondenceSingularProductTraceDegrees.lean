module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularProductTraceCup

@[expose] public section

/-! # Exact degree selection in the original singular product trace
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
open scoped TensorProduct DirectSum
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Every actual Kunneth summand outside the selected first-factor degree
has zero product trace.
Source: Hatcher, Algebraic Topology, §3.2, the cohomology Kunneth decomposition. -/
theorem singularProductTrace_other_degree (X Y : TopCat.{0})
    (hX : ∀ i : ℕ, Module.Finite ℚ (Cohomology ℚ X i)) (d k : ℕ)
    (τ : Cohomology ℚ X d →ₗ[ℚ] ℚ) (a : tensorDegreeIndex (d + k))
    (ha : a.1.1 ≠ d)
    (v : Cohomology ℚ X a.1.1 ⊗[ℚ] Cohomology ℚ Y a.1.2) :
    singularProductTrace X Y hX d k τ
      (rationalProductCohomologyEquiv X Y hX (d + k)
        (DirectSum.lof ℚ (tensorDegreeIndex (d + k))
          (fun b => Cohomology ℚ X b.1.1 ⊗[ℚ] Cohomology ℚ Y b.1.2) a v)) = 0 := by
  classical
  have hne : a ≠ (⟨(d, k), Finset.mem_antidiagonal.mpr rfl⟩ : tensorDegreeIndex (d + k)) := by
    intro h
    exact ha (congrArg (fun b : tensorDegreeIndex (d + k) => b.1.1) h)
  simp only [singularProductTrace, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, DirectSum.component.of, dif_neg hne, map_zero]

end HodgeLean.Foundations.Motives
