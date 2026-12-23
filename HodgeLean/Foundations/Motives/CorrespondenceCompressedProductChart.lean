module

public import HodgeLean.Foundations.Motives.CorrespondenceChartModelPointSupport
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ProductCharts

@[expose] public section

/-! # Original compressed chart parametrizations with a complex coordinate factor -/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Product coordinates formed from the original compressed inverse chart
and the identity on the original complex normal-coordinate space. -/
def compressedProductChart {M : Type} [TopologicalSpace M]
    (d r : ℕ) (e : OpenPartialHomeomorph M (Fin d → ℂ)) (x : M) (hx : x ∈ e.source) :
    OpenPartialHomeomorph (M × (Fin r → ℂ)) (Fin (d + r) → ℂ) :=
  ((chartModelEmbedding d e x hx).symm.prod (OpenPartialHomeomorph.refl (Fin r → ℂ))).trans
    (a3b5_appendCoordinatesEquiv d r).toHomeomorph.toOpenPartialHomeomorph

/-- These actual compressed product coordinates have full target. -/
theorem compressedProductChart_target {M : Type} [TopologicalSpace M]
    (d r : ℕ) (e : OpenPartialHomeomorph M (Fin d → ℂ)) (x : M) (hx : x ∈ e.source) :
    (compressedProductChart d r e x hx).target = Set.univ := by
  change Set.univ ∩ (a3b5_appendCoordinatesEquiv d r).symm ⁻¹'
    ((chartModelEmbedding d e x hx).source ×ˢ Set.univ) = Set.univ
  rw [chartModelEmbedding_source]
  simp only [Set.univ_prod_univ, Set.preimage_univ, Set.inter_univ]

/-- The distinguished product point lies in the original compressed product chart. -/
theorem mem_compressedProductChart_source {M : Type} [TopologicalSpace M]
    (d r : ℕ) (e : OpenPartialHomeomorph M (Fin d → ℂ)) (x : M) (hx : x ∈ e.source) :
    (x, (0 : Fin r → ℂ)) ∈ (compressedProductChart d r e x hx).source := by
  have hz : (0 : Fin d → ℂ) ∈ (chartModelEmbedding d e x hx).source := by
    rw [chartModelEmbedding_source]
    trivial
  have hm : x ∈ (chartModelEmbedding d e x hx).target := by
    simpa only [chartModelEmbedding_zero] using (chartModelEmbedding d e x hx).map_source hz
  exact ⟨⟨hm, trivial⟩, trivial⟩

/-- The actual distinguished product point has zero compressed product coordinates. -/
theorem compressedProductChart_zero {M : Type} [TopologicalSpace M]
    (d r : ℕ) (e : OpenPartialHomeomorph M (Fin d → ℂ)) (x : M) (hx : x ∈ e.source) :
    compressedProductChart d r e x hx (x, (0 : Fin r → ℂ)) = 0 := by
  have hz : (0 : Fin d → ℂ) ∈ (chartModelEmbedding d e x hx).source := by
    rw [chartModelEmbedding_source]
    trivial
  have hi : (chartModelEmbedding d e x hx).symm x = 0 := by
    simpa only [chartModelEmbedding_zero] using (chartModelEmbedding d e x hx).left_inv hz
  change Fin.append ((chartModelEmbedding d e x hx).symm x) (0 : Fin r → ℂ) = 0
  rw [hi]
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left, Pi.zero_apply]
  · simp only [Fin.append_right, Pi.zero_apply]

end HodgeLean.Foundations.Motives
