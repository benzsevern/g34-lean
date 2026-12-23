module

public import HodgeLean.Adapters.HolomorphicPeriodsCocycleProofs
import HodgeLean.Foundations.Motives.CorrespondenceSingularCochainExt

/-! A group two-cocycle evaluated on the two successive coordinate windings. -/

public noncomputable section

open CategoryTheory AlgebraicTopology.Simplicial HodgeLean.Adapters
open HodgeLean.Foundations.Motives

namespace HodgeLean.Foundations.Singular.WindingDefectProofs

variable {T : TopCat.{0}} {J : Type}
variable (q : J → (T ⟶ TopCat.of UnitAddCircle))

private def edgeWinding (σ : (TopCat.toSSet.obj T).obj (Opposite.op (SimplexCategory.mk 1)))
    (j : J) : ℤ :=
  circleWinding ((TopCat.toSSet.map (q j)).app _ σ)

private theorem edgeWinding_triangle
    (σ : (TopCat.toSSet.obj T).obj (Opposite.op (SimplexCategory.mk 2))) :
    let S := TopCat.toSSet.obj T
    edgeWinding q (S.δ 1 σ) = edgeWinding q (S.δ 2 σ) + edgeWinding q (S.δ 0 σ) := by
  dsimp only
  funext j
  let S := TopCat.toSSet.obj T
  let χ := cochainMap ℚ (TopCat.toSSet.map (q j)) 1 circleWindingCochain
  have hc : coboundary ℚ 1 χ = 0 := by
    rw [show χ = cochainMap ℚ (TopCat.toSSet.map (q j)) 1 circleWindingCochain from rfl,
      coboundary_cochainMap, coboundary_circleWindingCochain, map_zero]
  have he := congrArg (fun f : Cochain ℚ S 2 ↦ f (chainOfSimplex ℚ σ)) hc
  change coboundary ℚ 1 χ (chainOfSimplex ℚ σ) = 0 at he
  rw [coboundary_chainOfSimplex, Fin.sum_univ_three] at he
  simp only [χ, cochainMap_apply, chainOfSimplex_map, circleWindingCochain,
    simplexCochain_apply_chainOfSimplex] at he
  change (-1 : ℚ) ^ 0 • (edgeWinding q (S.δ 0 σ) j : ℚ) +
    (-1 : ℚ) ^ 1 • (edgeWinding q (S.δ 1 σ) j : ℚ) +
    (-1 : ℚ) ^ 2 • (edgeWinding q (S.δ 2 σ) j : ℚ) = 0 at he
  simp only [pow_zero, pow_one, neg_one_sq, one_smul, neg_one_smul] at he
  change edgeWinding q (S.δ 1 σ) j =
    edgeWinding q (S.δ 2 σ) j + edgeWinding q (S.δ 0 σ) j
  apply Int.cast_injective (α := ℚ)
  push_cast
  linear_combination -he

/-- The negative group defect on the front and back edge windings is a singular cocycle. -/
def windingDefectCocycle
    (K : (J → ℤ) → (J → ℤ) → ℤ)
    (hK : ∀ w v u, K v u - K (w + v) u + K w (v + u) - K w v = 0) :
    Cocycle ℚ (TopCat.toSSet.obj T) 2 :=
  let S := TopCat.toSSet.obj T
  ⟨simplexCochain ℚ S 2 fun σ ↦
    -(K (edgeWinding q (S.δ 0 σ)) (edgeWinding q (S.δ 2 σ)) : ℚ), by
    apply LinearMap.mem_ker.mpr
    apply singularCochain_ext_simplex ℚ T 3
    intro σ
    rw [coboundary_chainOfSimplex, LinearMap.zero_apply, Fin.sum_univ_four]
    simp only [simplexCochain_apply_chainOfSimplex]
    have h₀₁ : S.δ 2 (S.δ 2 σ) = S.δ 2 (S.δ 3 σ) :=
      (SSet.δ_comp_δ_apply (i := 2) (j := 2) (by decide) σ).symm
    have h₁₂ : S.δ 2 (S.δ 0 σ) = S.δ 0 (S.δ 3 σ) :=
      (SSet.δ_comp_δ_apply (i := 0) (j := 2) (by decide) σ).symm
    have h₂₃ : S.δ 0 (S.δ 1 σ) = S.δ 0 (S.δ 0 σ) :=
      SSet.δ_comp_δ_apply (i := 0) (j := 0) (by decide) σ
    have h₀₂ : S.δ 2 (S.δ 1 σ) = S.δ 1 (S.δ 3 σ) :=
      (SSet.δ_comp_δ_apply (i := 1) (j := 2) (by decide) σ).symm
    have h₁₃ : S.δ 0 (S.δ 2 σ) = S.δ 1 (S.δ 0 σ) :=
      SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide) σ
    rw [h₀₁, h₁₂, h₂₃, h₀₂, h₁₃, edgeWinding_triangle q, edgeWinding_triangle q, h₁₂]
    let front := edgeWinding q (S.δ 2 (S.δ 3 σ))
    let middle := edgeWinding q (S.δ 0 (S.δ 3 σ))
    let back := edgeWinding q (S.δ 0 (S.δ 0 σ))
    have h := congrArg (fun a : ℤ ↦ (a : ℚ)) (hK back middle front)
    push_cast at h
    simp only [add_comm back middle, add_comm middle front, front, middle, back] at h
    norm_num
    linear_combination h⟩

/-- The two winding arguments are ordered by the back edge and then the front edge. -/
theorem windingDefectCocycle_apply
    (K : (J → ℤ) → (J → ℤ) → ℤ)
    (hK : ∀ w v u, K v u - K (w + v) u + K w (v + u) - K w v = 0)
    (σ : (TopCat.toSSet.obj T).obj (Opposite.op (SimplexCategory.mk 2))) :
    let edge (i : Fin 3) (j : J) : ℤ :=
      circleWinding ((TopCat.toSSet.map (q j)).app _ ((TopCat.toSSet.obj T).δ i σ))
    (windingDefectCocycle q K hK).1 (chainOfSimplex ℚ σ) = -(K (edge 0) (edge 2) : ℚ) := by
  exact simplexCochain_apply_chainOfSimplex ℚ _ _ _ σ

#print axioms windingDefectCocycle
#print axioms windingDefectCocycle_apply

end HodgeLean.Foundations.Singular.WindingDefectProofs
