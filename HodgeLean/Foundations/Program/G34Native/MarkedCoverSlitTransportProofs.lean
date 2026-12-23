module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.FiniteConfigurationAmbientProofs
public import HodgeLean.Foundations.Program.G34Native.BranchConfigurationChartDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedCoverCoherence
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingAtlas
import HodgeLean.Foundations.Program.CoverAnalyticThree
import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

noncomputable section
open Set Topology
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

set_option maxHeartbeats 400000 in
theorem marked_plumbing_configuration_trivialization_aux
    (e : Fin 17 → ℕ)
    (h₁ : (1 : Fin 17 → ℂ) ∈ marked_smoothing_domain
      (smoothing_power_neighborhood marked_plumbing_neighborhood e))
    (s : marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e) →
      PrintedCoverIndex)
    (hcover : ∀ t, (markedPrintedGeometricPrymFamily.cover (s t)).branch =
      marked_plumbing_branches (fun j ↦ t.val j ^ e j)) :
    Nonempty (CoverConfigurationTrivialization
      (fun t ↦ markedPrintedGeometricPrymFamily.cover (s t)) ⟨1, h₁⟩) := by
  let B := marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e)
  let b₀ : B := ⟨1, h₁⟩
  let D := fun t : B ↦ markedPrintedGeometricPrymFamily.cover (s t)
  let F := markedPlumbingBaseBranches e
  let T := markedPlumbingBaseChart e
  let toBase (t : B) : (D t).puncturedBase ≃ₜ ↥(Set.range (F t))ᶜ :=
    Homeomorph.setCongr (congrArg (fun v : Fin 20 → OnePoint ℂ ↦ (Set.range v)ᶜ) (hcover t))
  let toCover : BranchConfigurationChart.Total F ≃ₜ PuncturedCoverConfiguration D :=
    Homeomorph.setCongr
      (s := {p : B × OnePoint ℂ | p.2 ∉ Set.range (F p.1)})
      (t := {p : B × OnePoint ℂ | p.2 ∈ (D p.1).puncturedBase})
      (Set.ext fun p ↦ by
        change p.2 ∉ Set.range (F p.1) ↔ p.2 ∉ Set.range (D p.1).branch
        exact Iff.of_eq (congrArg (fun v : Fin 20 → OnePoint ℂ ↦ p.2 ∉ Set.range v)
          (hcover p.1).symm))
  exact ⟨{
    chart := ((Homeomorph.refl B).prodCongr (toBase b₀)).trans (T.chart.trans toCover)
    move := fun t ↦ (toBase b₀).trans ((T.move t).trans (toBase t).symm)
    chart_fibre := fun t y ↦ by
      apply Subtype.ext
      exact congrArg (fun q : BranchConfigurationChart.Total F ↦ q.val)
        (T.chart_fibre t (toBase b₀ y))
    move_reference := fun y ↦ by
      apply Subtype.ext
      exact congrArg (fun q : ↥(Set.range (F b₀))ᶜ ↦ q.val)
        (T.move_reference (toBase b₀ y)) }⟩

set_option maxHeartbeats 400000 in
theorem marked_cover_slit_match_of_equivariant_maps_aux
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
          MulOpposite.op (D₀.root j.rev) := by
  have hrefData := markedPrintedGeometricPrymFamily_slit_presentation
  rw [← href] at hrefData
  obtain ⟨y, x, γ, hprod, huniv, hmono, _, hslits⟩ := hrefData
  refine ⟨y, x, γ, hprod, huniv, hmono, hslits, ?_⟩
  intro t
  obtain ⟨Φ, hequiv, hcomm⟩ := hmap t
  let D := fun t ↦ markedPrintedGeometricPrymFamily.cover (s t)
  let D₀ := D ⟨1, h₁⟩
  have hx : D₀.puncturedMap x = y := x.property
  let x₁ : (D t).puncturedMap ⁻¹' {T.move t y} :=
    ⟨Φ x, (hcomm x).trans (congrArg (T.move t) hx)⟩
  refine ⟨x₁, fun j ↦ ?_⟩
  exact (caf_fundamentalGroupToMulOpposite_map
    (D t).puncturedMap_isQuotientCoveringMap D₀.puncturedMap_isQuotientCoveringMap
    Φ ⟨T.move t, (T.move t).continuous⟩ Φ.continuous hequiv hcomm x x₁ rfl (γ j)).symm.trans
      (hmono j)


end HodgeLean.Foundations.Program.G34Native
