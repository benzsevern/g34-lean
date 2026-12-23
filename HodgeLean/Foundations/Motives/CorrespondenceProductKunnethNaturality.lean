module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularProductTraceCup

@[expose] public section

/-! # Actual right-factor naturality of the original singular Kunneth comparison
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
open scoped TensorProduct DirectSum
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original Kunneth map retains actual pullback on the second factor in
every bidegree, including arbitrary noncompact second factors.
Source: Hatcher, Algebraic Topology, §3.2, naturality of the cross product. -/
theorem rationalProductCohomologyEquiv_naturality_right
    (X Y Y' : TopCat.{0})
    (hX : ∀ i : ℕ, Module.Finite ℚ (Cohomology ℚ X i)) (n : ℕ) (g : Y' ⟶ Y) :
    (rationalProductCohomologyEquiv X Y' hX n).toLinearMap.comp
      (DirectSum.lmap (fun a : tensorDegreeIndex n =>
        TensorProduct.map (LinearMap.id : Cohomology ℚ X a.1.1 →ₗ[ℚ] Cohomology ℚ X a.1.1)
          (cohomologyMap ℚ a.1.2 g))) =
      (cohomologyMap ℚ n (topologicalProductMap (𝟙 X) g)).comp
        (rationalProductCohomologyEquiv X Y hX n).toLinearMap := by
  classical
  apply DirectSum.linearMap_ext
  intro a
  obtain ⟨⟨i, j⟩, ha⟩ := a
  have hij : i + j = n := Finset.mem_antidiagonal.mp ha
  subst n
  apply TensorProduct.ext'
  intro u v
  simp only [LinearMap.comp_apply, DirectSum.lmap_lof, TensorProduct.map_tmul,
    LinearMap.id_apply, LinearEquiv.coe_coe]
  rw [rationalProductCohomologyEquiv_tmul, rationalProductCohomologyEquiv_tmul,
    cohomologyMap_cup]
  have hfst : topologicalProductMap (𝟙 X) g ≫ productFirst X Y = productFirst X Y' := by
    ext y
    rfl
  have hsnd : topologicalProductMap (𝟙 X) g ≫ productSecond X Y = productSecond X Y' ≫ g := by
    ext y
    rfl
  have hf : cohomologyMap ℚ i (topologicalProductMap (𝟙 X) g)
      (cohomologyMap ℚ i (productFirst X Y) u) = cohomologyMap ℚ i (productFirst X Y') u := by
    have h := congrArg (fun L => L u)
      (cohomologyMap_comp ℚ i (topologicalProductMap (𝟙 X) g) (productFirst X Y))
    rw [hfst] at h
    exact h.symm
  have hs : cohomologyMap ℚ j (topologicalProductMap (𝟙 X) g)
      (cohomologyMap ℚ j (productSecond X Y) v) =
      cohomologyMap ℚ j (productSecond X Y') (cohomologyMap ℚ j g v) := by
    have h := congrArg (fun L => L v)
      (cohomologyMap_comp ℚ j (topologicalProductMap (𝟙 X) g) (productSecond X Y))
    rw [hsnd, cohomologyMap_comp] at h
    exact h.symm
  rw [hf, hs]

end HodgeLean.Foundations.Motives
