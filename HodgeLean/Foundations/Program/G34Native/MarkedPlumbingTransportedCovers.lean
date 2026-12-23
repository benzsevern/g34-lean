module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingTransportedCoversProofs
import HodgeLean.Foundations.Program.G34Native.MarkedCoverCoherence

@[expose] public section

noncomputable section
open Set Topology
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

local notation "Slit" e =>
  marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e)

/-! Implication from the positive plumbing chart to compact covers carrying its
transported slit marking. The comparison away from the reference with the
independently selected printed covers is open. -/

/-- Export compact fibres using the actual reference slit generators transported by
the positive chart and keep the reference cover at the all-ones parameter.
Source: `markedPlumbingReferenceCoverData`, `NielsenPeripheralCoverExport.ofPresentation`,
`markedPrintedGeometricPrymFamily_slit_presentation`, and G34 v1.5, Appendix A. -/
theorem marked_plumbing_compact_transport (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) :
    ∃ F : ↥(Slit e) → GaloisCurveCover PrintedReflectionGroup 20,
      MarkedPlumbingTransportedMarking e he (markedPlumbingPositiveChart e he) F :=
  marked_plumbing_compact_transport_aux e he

/-- Select the compact family with the fixed transported marking.
Source: `marked_plumbing_compact_transport`. -/
def markedPlumbingTransportedFamily (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) :
    ↥(Slit e) → GaloisCurveCover PrintedReflectionGroup 20 :=
  Classical.choose (marked_plumbing_compact_transport e he)

/-- The selected compact family realizes the exact marking on its punctured maps.
Source: `marked_plumbing_compact_transport`. -/
theorem markedPlumbingTransportedFamily_marking (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) :
    MarkedPlumbingTransportedMarking e he (markedPlumbingPositiveChart e he)
      (markedPlumbingTransportedFamily e he) :=
  Classical.choose_spec (marked_plumbing_compact_transport e he)

example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) :
    MarkedPlumbingTransportedMarking e he (markedPlumbingPositiveChart e he)
      (markedPlumbingTransportedFamily e he) :=
  markedPlumbingTransportedFamily_marking e he

set_option maxHeartbeats 400000 in
example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) :
    let F := markedPlumbingTransportedFamily e he
    let b₀ := markedPlumbingSlitReference e he
    let ι := puncturedCoverConfigurationFibre F
    ∃ y : (F b₀).puncturedBase, ∃ x : (F b₀).puncturedMap ⁻¹' {y},
      ∃ ρ : FundamentalGroup (PuncturedCoverConfiguration F) (ι b₀ y) →*
        MulOpposite PrintedReflectionGroup,
        ρ.comp (FundamentalGroup.map (ι b₀) y) =
          (F b₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x := by
  obtain ⟨_, _, _, U, _, y, x, γ, hp, hu, _, _, hmatch⟩ :=
    markedPlumbingTransportedFamily_marking e he
  obtain ⟨ρ, href, _⟩ :=
    CoverConfigurationTrivialization.based_coherence U y x γ hp hu (hmatch := hmatch)
  exact ⟨y, x, ρ, href⟩

/-- Identify the punctured surfaces of equal cover records equivariantly over the sphere.
Source: Equality induction on `GaloisCurveCover` and `Homeomorph.refl`. -/
theorem reference_surface_identification {G : Type} [Group G] {r : ℕ}
    {A B : GaloisCurveCover G r} (h : B = A) :
    ∃ I : A.puncturedSurface ≃ₜ B.puncturedSurface,
      (∀ (g : G) z, I (g • z) = g • I z) ∧
      ∀ z, (B.puncturedMap (I z)).val = (A.puncturedMap z).val :=
  reference_surface_identification_aux h

example {G : Type} [Group G] {r : ℕ} (A : GaloisCurveCover G r) :
    ∃ I : A.puncturedSurface ≃ₜ A.puncturedSurface,
      (∀ (g : G) z, I (g • z) = g • I z) ∧
      ∀ z, (A.puncturedMap (I z)).val = (A.puncturedMap z).val :=
  reference_surface_identification rfl

/-- The two actual based monodromies agree at every chart-transported generator
after one deck conjugation per fibre.
Source: Hatcher, Algebraic Topology, §1.3, classification of connected covers. -/
def MarkedPlumbingSimultaneousConjugacy (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) : Prop :=
  let F := markedPlumbingTransportedFamily e he
  let D := markedPlumbingSelectedCover e he
  let b₀ := markedPlumbingSlitReference e he
  let T := markedPlumbingPositiveChart e he
  ∃ (y : (D b₀).puncturedBase) (γ : Fin 20 → FundamentalGroup (D b₀).puncturedBase y),
    MarkedCoverSlitPresentation.ReferenceSlits (Set.range (D b₀).branch) y γ ∧
    (List.ofFn γ).prod = 1 ∧
    (∀ (K : Type) [Group K] (v : Fin 20 → K), (List.ofFn v).prod = 1 →
      ∃! φ : FundamentalGroup (D b₀).puncturedBase y →* K, ∀ j, φ (γ j) = v j) ∧
    ∀ t, ∃ hb : (D t).branch = (F t).branch,
      let E := (T.move t).trans (Homeomorph.setCongr
        (congrArg (fun b : Fin 20 → OnePoint ℂ ↦ (Set.range b)ᶜ) hb))
      ∃ (u : (D t).puncturedMap ⁻¹' {T.move t y})
        (v : (F t).puncturedMap ⁻¹' {E y}) (g : PrintedReflectionGroup),
        ∀ j, ((F t).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite v
            (FundamentalGroup.map ⟨E, E.continuous⟩ y (γ j))).unop =
          g * ((D t).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite u
            (FundamentalGroup.map ⟨T.move t, (T.move t).continuous⟩ y (γ j))).unop * g⁻¹

end HodgeLean.Foundations.Program.G34Native
