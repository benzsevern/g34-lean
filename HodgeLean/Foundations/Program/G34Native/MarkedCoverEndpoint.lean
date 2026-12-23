module
-- shake: keep-all

public import HodgeLean.Foundations.ProductQuotientCover
public import HodgeLean.Foundations.Program.G34Native.MarkedCoverEndpointProofs
import HodgeLean.Foundations.Program.G34Native.MarkedCoverSlitTransport

/-! Implication from a reference quotient covering and a base chart to a product
quotient covering of the moving configuration. Compatible fibre identifications
supply the equivariant maps required by the slit consumer. -/

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

open Set

/-- The moving configuration has the quotient covering obtained from the
reference punctured cover and the base chart.
Source: `GaloisCurveCover.puncturedMap_isQuotientCoveringMap` and
Mathlib `IsQuotientCoveringMap.homeomorph_comp`. -/
theorem coverConfigurationModelProjection_isQuotientCoveringMap
    {B G : Type} [TopologicalSpace B] [Group G] [Finite G] {r : ℕ}
    {D : B → GaloisCurveCover G r} {b₀ : B}
    (T : CoverConfigurationTrivialization D b₀) :
    letI := coverConfigurationTrivialParameterAction B G
    IsQuotientCoveringMap (coverConfigurationModelProjection T) G :=
  by
    letI := coverConfigurationTrivialParameterAction B G
    exact (HodgeLean.Foundations.ProductQuotientCover.isQuotientCoveringMap_id_prodMap
      (B := B) (D b₀).puncturedMap_isQuotientCoveringMap).homeomorph_comp T.chart

example {B G : Type} [TopologicalSpace B] [Group G] [Finite G] {r : ℕ}
    {D : B → GaloisCurveCover G r} {b₀ : B}
    (T : CoverConfigurationTrivialization D b₀) :
    IsCoveringMap (coverConfigurationModelProjection T) := by
  letI := coverConfigurationTrivialParameterAction B G
  exact (coverConfigurationModelProjection_isQuotientCoveringMap T).isCoveringMap

/-- Compatible fibre identifications give equivariant maps over the chart moves.
Source: `CoverConfigurationTrivialization.chart_fibre` and
`Homeomorph.apply_symm_apply`. -/
theorem coverConfigurationFibreMaps_of_identifications
    {B G : Type} [TopologicalSpace B] [Group G] {r : ℕ}
    {D : B → GaloisCurveCover G r} {b₀ : B}
    (T : CoverConfigurationTrivialization D b₀)
    (j : ∀ b, (D b).puncturedSurface ≃ₜ
      {x : B × (D b₀).puncturedSurface //
        (coverConfigurationModelProjection T x).val.1 = b})
    (hj : ∀ b z, coverConfigurationModelProjection T (j b z).val =
      puncturedCoverConfigurationFibre D b ((D b).puncturedMap z))
    (hjG : ∀ b (g : G) z,
      (j b (g • z)).val = ((j b z).val.1, g • (j b z).val.2)) :
    ∀ b, ∃ Φ : C((D b₀).puncturedSurface, (D b).puncturedSurface),
      (∀ (g : G) z, Φ (g • z) = g • Φ z) ∧
      ∀ z, (D b).puncturedMap (Φ z) = T.move b ((D b₀).puncturedMap z) :=
  coverConfigurationFibreMaps_of_identifications_aux T j hj hjG

local notation "Slit" e =>
  marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e)

set_option maxHeartbeats 400000 in
example (e : Fin 17 → ℕ) (h₁ : (1 : Fin 17 → ℂ) ∈ Slit e)
    (s : ↥(Slit e) → PrintedCoverIndex) (href : s ⟨1, h₁⟩ = printedCoverBase)
    (T : CoverConfigurationTrivialization
      (fun t ↦ markedPrintedGeometricPrymFamily.cover (s t)) ⟨1, h₁⟩)
    (j : ∀ t, (markedPrintedGeometricPrymFamily.cover (s t)).puncturedSurface ≃ₜ
      {x : ↥(Slit e) ×
        (markedPrintedGeometricPrymFamily.cover (s ⟨1, h₁⟩)).puncturedSurface //
        (coverConfigurationModelProjection T x).val.1 = t})
    (hj : ∀ t z, coverConfigurationModelProjection T (j t z).val =
      puncturedCoverConfigurationFibre (fun t ↦ markedPrintedGeometricPrymFamily.cover (s t)) t ((markedPrintedGeometricPrymFamily.cover (s t)).puncturedMap z))
    (hjG : ∀ t (g : PrintedReflectionGroup) z,
      (j t (g • z)).val = ((j t z).val.1, g • (j t z).val.2)) :
    let D := fun t ↦ markedPrintedGeometricPrymFamily.cover (s t)
    let D₀ := D ⟨1, h₁⟩
    ∃ (y : D₀.puncturedBase) (x : D₀.puncturedMap ⁻¹' {y})
      (loops : Fin 20 → FundamentalGroup D₀.puncturedBase y),
      MarkedCoverSlitPresentation.ReferenceSlits (Set.range D₀.branch) y loops ∧
      ∀ t, ∃ x₁ : (D t).puncturedMap ⁻¹' {T.move t y}, ∀ k,
        (D t).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x₁
          (FundamentalGroup.map ⟨T.move t, (T.move t).continuous⟩ y (loops k)) =
        MulOpposite.op (D₀.root k.rev) := by
  obtain ⟨y, x, loops, _, _, _, hslits, hmatch⟩ :=
    marked_cover_slit_match_of_equivariant_maps e h₁ s href T
      (hmap := coverConfigurationFibreMaps_of_identifications T j hj hjG)
  exact ⟨y, x, loops, hslits, hmatch⟩

end HodgeLean.Foundations.Program.G34Native
