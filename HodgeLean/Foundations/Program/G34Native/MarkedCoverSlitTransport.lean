module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.FiniteConfigurationAmbient
public import HodgeLean.Foundations.Program.G34Native.MarkedCoverSlitTransportProofs
public import HodgeLean.Foundations.Program.G34Native.MarkedPhiChartInputs

/-! Implication from finite configuration motion to the marked punctured-base chart,
and from deck-equivariant maps over that chart to matching slit generators. -/

@[expose] public section

noncomputable section
open Set Topology
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

set_option maxHeartbeats 400000 in
/-- Restrict the normalized ambient transport along the straight segments from one to the
slit parameters to the actual punctured bases of the marked covers.
Source: `finite_configuration_ambient_of_homotopy`, `marked_plumbing_distinct`,
and G34 v1.5, Lemma 8.2 and Appendix A. -/
theorem marked_plumbing_configuration_trivialization
    (e : Fin 17 → ℕ)
    (h₁ : (1 : Fin 17 → ℂ) ∈ marked_smoothing_domain
      (smoothing_power_neighborhood marked_plumbing_neighborhood e))
    (s : marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e) →
      PrintedCoverIndex)
    (hcover : ∀ t, (markedPrintedGeometricPrymFamily.cover (s t)).branch =
      marked_plumbing_branches (fun j ↦ t.val j ^ e j)) :
    Nonempty (CoverConfigurationTrivialization
      (fun t ↦ markedPrintedGeometricPrymFamily.cover (s t)) ⟨1, h₁⟩) :=
  marked_plumbing_configuration_trivialization_aux e h₁ s hcover

example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) :
    ∃ h₁ : (1 : Fin 17 → ℂ) ∈ marked_smoothing_domain
      (smoothing_power_neighborhood marked_plumbing_neighborhood e),
      ∃ s : marked_smoothing_domain
          (smoothing_power_neighborhood marked_plumbing_neighborhood e) → PrintedCoverIndex,
        s ⟨1, h₁⟩ = printedCoverBase ∧
        Nonempty (CoverConfigurationTrivialization
          (fun t ↦ markedPrintedGeometricPrymFamily.cover (s t)) ⟨1, h₁⟩) := by
  obtain ⟨_, h₁, s, href, hmark⟩ := marked_plumbing_slit_indices e he
  exact ⟨h₁, s, href,
    marked_plumbing_configuration_trivialization e h₁ s (fun t ↦ (hmark t).2)⟩

set_option maxHeartbeats 400000 in
/-- Equivariant maps over the chosen fibre moves transport the actual monodromy of the
reference slit generators to every marked cover.
Source: `markedPrintedGeometricPrymFamily_slit_presentation` and
`caf_fundamentalGroupToMulOpposite_map` (Hatcher, Algebraic Topology, §1.3). -/
theorem marked_cover_slit_match_of_equivariant_maps
    (e : Fin 17 → ℕ)
    (h₁ : (1 : Fin 17 → ℂ) ∈ marked_smoothing_domain
      (smoothing_power_neighborhood marked_plumbing_neighborhood e))
    (s : marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e) →
      PrintedCoverIndex)
    (href : s ⟨1, h₁⟩ = printedCoverBase)
    (T : CoverConfigurationTrivialization (fun t ↦ markedPrintedGeometricPrymFamily.cover (s t))
      ⟨1, h₁⟩)
    (hmap :
      let D := fun t ↦ markedPrintedGeometricPrymFamily.cover (s t)
      let D₀ := D ⟨1, h₁⟩
      ∀ t, ∃ Φ : C(D₀.puncturedSurface, (D t).puncturedSurface),
        (∀ (g : PrintedReflectionGroup) z, Φ (g • z) = g • Φ z) ∧
        ∀ z, (D t).puncturedMap (Φ z) = T.move t (D₀.puncturedMap z)) :
      let D := fun t ↦ markedPrintedGeometricPrymFamily.cover (s t)
      let D₀ := D ⟨1, h₁⟩
      ∃ (y : D₀.puncturedBase) (x : D₀.puncturedMap ⁻¹' {y})
        (γ : Fin 20 → FundamentalGroup D₀.puncturedBase y),
        (List.ofFn γ).prod = 1 ∧
        (∀ (K : Type) [Group K] (v : Fin 20 → K), (List.ofFn v).prod = 1 →
          ∃! φ : FundamentalGroup D₀.puncturedBase y →* K, ∀ j, φ (γ j) = v j) ∧
        (∀ j, D₀.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x (γ j) =
          MulOpposite.op (D₀.root j.rev)) ∧
        MarkedCoverSlitPresentation.ReferenceSlits (Set.range D₀.branch) y γ ∧
        ∀ t, ∃ x₁ : (D t).puncturedMap ⁻¹' {T.move t y}, ∀ j,
          (D t).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x₁
            (FundamentalGroup.map ⟨T.move t, (T.move t).continuous⟩ y (γ j)) =
          MulOpposite.op (D₀.root j.rev) :=
  marked_cover_slit_match_of_equivariant_maps_aux e h₁ s href T hmap

set_option maxHeartbeats 400000 in
example (e : Fin 17 → ℕ)
    (h₁ : (1 : Fin 17 → ℂ) ∈ marked_smoothing_domain
      (smoothing_power_neighborhood marked_plumbing_neighborhood e)) :
    let D := markedPrintedGeometricPrymFamily.cover printedCoverBase
    ∃ (y : D.puncturedBase) (x : D.puncturedMap ⁻¹' {y})
      (γ : Fin 20 → FundamentalGroup D.puncturedBase y),
      MarkedCoverSlitPresentation.ReferenceSlits (Set.range D.branch) y γ ∧
      ∃ x₁ : D.puncturedMap ⁻¹' {y}, ∀ j,
        D.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x₁
          (FundamentalGroup.map (ContinuousMap.id _) y (γ j)) =
        MulOpposite.op (D.root j.rev) := by
  let T : CoverConfigurationTrivialization
      (fun _ : marked_smoothing_domain
          (smoothing_power_neighborhood marked_plumbing_neighborhood e) ↦
        markedPrintedGeometricPrymFamily.cover printedCoverBase) ⟨1, h₁⟩ :=
    { chart :=
        { toFun := fun p ↦ ⟨(p.1, p.2.val), p.2.property⟩
          invFun := fun p ↦ (p.val.1, ⟨p.val.2, p.property⟩)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          continuous_toFun := (continuous_fst.prodMk
            (continuous_subtype_val.comp continuous_snd)).subtype_mk _
          continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
            ((continuous_snd.comp continuous_subtype_val).subtype_mk _) }
      move := fun _ ↦ Homeomorph.refl _
      chart_fibre := fun _ _ ↦ rfl
      move_reference := fun _ ↦ rfl }
  obtain ⟨y, x, γ, _, _, _, hslits, hmove⟩ :=
    marked_cover_slit_match_of_equivariant_maps e h₁ (fun _ ↦ printedCoverBase) rfl T
      (fun _ ↦ ⟨ContinuousMap.id _, fun _ _ ↦ rfl, fun _ ↦ rfl⟩)
  exact ⟨y, x, γ, hslits, hmove ⟨1, h₁⟩⟩

end HodgeLean.Foundations.Program.G34Native
