module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPuncturedCoverTransportProofs
public import HodgeLean.Foundations.Program.G34Native.MarkedCoverSlitTransport

/-! Implication from a total covering of the moving branch complement to the equivariant
endpoint maps over the chosen punctured-base chart. -/
@[expose] public section

noncomputable section
open HodgeLean.Foundations.Library.Hurwitz

open Set Topology
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

/-- Lift motion along a parameter path through the chosen configuration chart, starting
with the reference fibre inclusion. The endpoint belongs to the target punctured fibre
and commutes with the given deck actions.
Source: Mathlib `IsCoveringMap.liftHomotopy`, Hatcher, Algebraic Topology,
Propositions 1.30 and 1.34, and `TopologicalCoverFamily.deck_fibre`. -/
theorem punctured_cover_maps_of_total_covering
    {B G : Type} [TopologicalSpace B] [Group G] {r : ℕ}
    {D : B → GaloisCurveCover G r} {b₀ b : B}
    (F : TopologicalCoverFamily D) (hF : IsCoveringMap (puncturedConfigurationMap F))
    (T : CoverConfigurationTrivialization D b₀) (p : Path b₀ b) :
    ∃ Φ : C((D b₀).puncturedSurface, (D b).puncturedSurface),
      (∀ (g : G) z, Φ (g • z) = g • Φ z) ∧
      ∀ z, (D b).puncturedMap (Φ z) = T.move b ((D b₀).puncturedMap z) :=
  punctured_cover_maps_of_total_covering_aux F hF T p

set_option maxHeartbeats 400000 in
example
    (e : Fin 17 → ℕ)
    (h₁ : (1 : Fin 17 → ℂ) ∈ marked_smoothing_domain
      (smoothing_power_neighborhood marked_plumbing_neighborhood e))
    (s : marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e) →
      PrintedCoverIndex)
    (href : s ⟨1, h₁⟩ = printedCoverBase)
    (hcover : ∀ t, (markedPrintedGeometricPrymFamily.cover (s t)).branch =
      marked_plumbing_branches (fun j ↦ t.val j ^ e j))
    (F : TopologicalCoverFamily (fun t ↦ markedPrintedGeometricPrymFamily.cover (s t)))
    (hF : IsCoveringMap (puncturedConfigurationMap F))
    (paths : ∀ t : marked_smoothing_domain
      (smoothing_power_neighborhood marked_plumbing_neighborhood e), Path ⟨1, h₁⟩ t) :
      let D := fun t ↦ markedPrintedGeometricPrymFamily.cover (s t)
      let D₀ := D ⟨1, h₁⟩
      let T := Classical.choice (marked_plumbing_configuration_trivialization e h₁ s hcover)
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
  let T := Classical.choice (marked_plumbing_configuration_trivialization e h₁ s hcover)
  exact marked_cover_slit_match_of_equivariant_maps e h₁ s href T
    (hmap := fun t ↦ punctured_cover_maps_of_total_covering F hF T (paths t))

end HodgeLean.Foundations.Program.G34Native
