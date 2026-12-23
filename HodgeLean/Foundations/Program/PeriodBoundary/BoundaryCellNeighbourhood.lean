module

public import HodgeLean.Foundations.Program.PeriodDomainGeometry

@[expose] public section


/-! # Bounded cell coordinates on an ambient neighbourhood -/
noncomputable section
open Module Set Filter Topology Metric
open scoped TensorProduct
namespace HodgeLean.Foundations.Program

/-- Every positive coordinate radius contains the compact-dual part of an
ambient flag neighbourhood of the cell centre.
Source: Borel--Tits, Publ. Math. IHES 27 (1965), §4, the big-cell embedding;
Schmid, Invent. Math. 22 (1973), §8, (8.14). -/
theorem boundary_cell_bounded_neighbourhood
    {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (n : ℤ) (Q : LinearMap.BilinForm ℚ V) (f : ℤ → ℕ)
    (hQ : Q.Nondegenerate) (hs : ∀ x y, Q x y = (-1 : ℚ) ^ n * Q y x)
    {G₀ C : d1b_Flag V} (h₀ : G₀ ∈ d1b_CompactDual n Q f)
    (hC : C ∈ d1b_CompactDual n Q f) (ho : d1b_IsOpposite n G₀ C)
    (r : ℝ) (hr : 0 < r) :
    ∃ U : Set (d1b_Flag V), U ∈ 𝓝 G₀ ∧ ∀ G ∈ U,
      G ∈ d1b_CompactDual n Q f →
      ∃ Y : d1b_nilCoord Q C, ‖Y‖ < r ∧ d1b_cell G₀ (Y : _) = G := by
  classical
  let cell := fun Y : d1b_nilCoord Q C ↦ d1b_cell G₀ (Y : _)
  have he : IsEmbedding cell := d1b_isEmbedding_cell n Q f hQ hs h₀ hC ho
  have hz : cell (0 : d1b_nilCoord Q C) = G₀ := by
    funext p
    simp [cell, d1b_cell, PeriodDomainGeometryGeo_expNil_zero, Module.End.one_eq_id]
  have hb : ball (0 : d1b_nilCoord Q C) r ∈ 𝓝 (0 : d1b_nilCoord Q C) :=
    isOpen_ball.mem_nhds (mem_ball_self hr)
  rw [he.isInducing.nhds_eq_comap (0 : d1b_nilCoord Q C), hz] at hb
  obtain ⟨U, hU, hUse⟩ := Filter.mem_comap.mp hb
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.mp (d1b_isOpen_opposite n Q f C)
  have hG₀O : G₀ ∈ O := by
    have ht : (⟨G₀, h₀⟩ : d1b_CompactDual n Q f) ∈ Subtype.val ⁻¹' O := by
      rw [hOeq]
      exact ho
    exact ht
  refine ⟨U ∩ O, inter_mem hU (hO.mem_nhds hG₀O), ?_⟩
  intro G hG hGc
  have hGo : d1b_IsOpposite n G C := by
    have ht : (⟨G, hGc⟩ : d1b_CompactDual n Q f) ∈ Subtype.val ⁻¹' O := hG.2
    rw [hOeq] at ht
    exact ht
  have hR : range cell = {G | G ∈ d1b_CompactDual n Q f ∧ d1b_IsOpposite n G C} :=
    d1b_range_cell n Q f hQ hs h₀ hC ho
  have hGin : G ∈ range cell := by rw [hR]; exact ⟨hGc, hGo⟩
  obtain ⟨Y, hY⟩ := hGin
  refine ⟨Y, ?_, hY⟩
  have hyU : cell Y ∈ U := hY.symm ▸ hG.1
  simpa only [mem_ball, dist_zero_right] using hUse hyU

#print axioms boundary_cell_bounded_neighbourhood
end HodgeLean.Foundations.Program
