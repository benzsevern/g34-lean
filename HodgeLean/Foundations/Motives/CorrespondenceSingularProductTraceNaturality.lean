module

public import HodgeLean.Foundations.Motives.CorrespondenceProductKunnethNaturality
public import HodgeLean.Foundations.Motives.CorrespondenceTensorTraceNaturality

@[expose] public section

/-! # Actual product trace under arbitrary second-factor restriction
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
open scoped TensorProduct DirectSum
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original singular product trace commutes with every actual pullback
in the second factor, without compactness of that factor.
Source: Hatcher, Algebraic Topology, §3.2, naturality of the cross product. -/
theorem singularProductTrace_naturality_right (X Y Y' : TopCat.{0})
    (hX : ∀ i : ℕ, Module.Finite ℚ (Cohomology ℚ X i)) (d k : ℕ)
    (τ : Cohomology ℚ X d →ₗ[ℚ] ℚ) (g : Y' ⟶ Y)
    (c : Cohomology ℚ (TopCat.of (X × Y)) (d + k)) :
    cohomologyMap ℚ k g (singularProductTrace X Y hX d k τ c) =
      singularProductTrace X Y' hX d k τ
        (cohomologyMap ℚ (d + k) (topologicalProductMap (𝟙 X) g) c) := by
  let E := rationalProductCohomologyEquiv X Y hX (d + k)
  let E' := rationalProductCohomologyEquiv X Y' hX (d + k)
  let H := cohomologyMap ℚ (d + k) (topologicalProductMap (𝟙 X) g)
  let L := DirectSum.lmap (fun a : tensorDegreeIndex (d + k) =>
    TensorProduct.map (LinearMap.id : Cohomology ℚ X a.1.1 →ₗ[ℚ] Cohomology ℚ X a.1.1)
      (cohomologyMap ℚ a.1.2 g))
  have hconj : E'.symm (H c) = L (E.symm c) := by
    apply E'.injective
    rw [E'.apply_symm_apply]
    have hn := congrArg (fun F => F (E.symm c))
      (rationalProductCohomologyEquiv_naturality_right X Y Y' hX (d + k) g)
    change E' (L (E.symm c)) = H (E (E.symm c)) at hn
    rw [E.apply_symm_apply] at hn
    exact hn.symm
  let a : tensorDegreeIndex (d + k) := ⟨(d, k), Finset.mem_antidiagonal.mpr rfl⟩
  let M := fun b : tensorDegreeIndex (d + k) =>
    Cohomology ℚ X b.1.1 ⊗[ℚ] Cohomology ℚ Y b.1.2
  let M' := fun b : tensorDegreeIndex (d + k) =>
    Cohomology ℚ X b.1.1 ⊗[ℚ] Cohomology ℚ Y' b.1.2
  let π := DirectSum.component ℚ _ M a
  let π' := DirectSum.component ℚ _ M' a
  let v := π (E.symm c)
  have hπ : π' (L (E.symm c)) =
      TensorProduct.map LinearMap.id (cohomologyMap ℚ k g) v := rfl
  have hleft : singularProductTrace X Y hX d k τ c =
      (TensorProduct.lid ℚ (Cohomology ℚ Y k))
        (TensorProduct.map τ LinearMap.id v) := by
    simp only [singularProductTrace, LinearMap.comp_apply, LinearEquiv.coe_coe,
      v, π, π', E, E', a, M, M']
  have hright : singularProductTrace X Y' hX d k τ (H c) =
      (TensorProduct.lid ℚ (Cohomology ℚ Y' k))
        (TensorProduct.map τ LinearMap.id (π' (E'.symm (H c)))) := by
    simp only [singularProductTrace, LinearMap.comp_apply, LinearEquiv.coe_coe,
      v, π, π', E, E', a, M, M']
  rw [hleft, hright, hconj, hπ]
  exact tensor_trace_map_right τ (cohomologyMap ℚ k g) v

end HodgeLean.Foundations.Motives
