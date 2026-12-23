module

public import HodgeLean.Foundations.Program.PrymParabolicIntersectionDualReplacement

@[expose] public section

/-! # The cap-to-dual correction stays inside the original singular triangle -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- The correction is the image of a two-chain in the domain triangle itself.
Thus it remains inside every open subset containing that triangle's image.
Source: Hatcher, Algebraic Topology, §3.3, barycentric dual cells; §2.1,
homology of a contractible simplex. -/
theorem triangle_cap_correction_supported {T : Type} [TopologicalSpace T]
    (σ : C(StdSimplex ℝ (Fin 3), T)) (α : Fin 3 → ℤ)
    (hα : α 0 - α 1 + α 2 = 0) :
    ∃ u : Simplicial.ChainGroup ℤ
        (TopCat.toSSet.obj (TopCat.of (StdSimplex ℝ (Fin 3)))) 2,
      Simplicial.boundary ℤ 1 (hg8_chainMap σ 2 u) =
        α 2 • Simplicial.chainOfSimplex ℤ (b3Rest2_pathSimplex (hg5_face σ 0)) -
          hga_trianglePathChain (hga_dualSpoke σ) α +
          hga_trianglePathChain (fun k ↦ hga_edgeTail (hg5_face σ k)) α := by
  let S := StdSimplex ℝ (Fin 3)
  let e := ContinuousMap.id S
  obtain ⟨u, hu⟩ := hga_triangle_cycle_bounds _ (hga_triangle_cap_correction_cycle e α hα)
  refine ⟨u, ?_⟩
  have hn := ConcreteCategory.congr_hom
    ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom σ))
      (ModuleCat.of ℤ ℤ)).comm 2 1) u
  change Simplicial.boundary ℤ 1 (hg8_chainMap σ 2 u) =
    hg8_chainMap σ 1 (Simplicial.boundary ℤ 1 u) at hn
  rw [hn, hu]
  simp only [hga_trianglePathChain, map_add, map_sub, map_zsmul, hga_pathChain_map]
  rfl

end HodgeLean.Foundations.Program.G34Native
