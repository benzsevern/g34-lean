module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingTransportedCoversDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingPositiveChartProofs

@[expose] public section

noncomputable section
open Set Topology
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

local notation "Slit" e =>
  marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e)

/-! Implication from the marked plumbing paths to a chart carrying positive lassos. -/

/-- Along the marked slit, an ambient motion starting at the identity preserves the
positive lasso class at each ordered puncture.
Source: `markedPlumbingSlitPath`, `markedPlumbingSlitPath_reference`,
`finite_configuration_ambient_of_homotopy`, and Hatcher, Algebraic Topology, §1.3. -/
theorem marked_plumbing_positive_chart (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) :
    ∃ T : CoverConfigurationTrivialization (markedPlumbingSelectedCover e he) (markedPlumbingSlitReference e he),
      T.PreservesPositiveLassos :=
  marked_plumbing_positive_chart_aux e he

example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) :
    ∃ T : CoverConfigurationTrivialization (markedPlumbingSelectedCover e he)
      (markedPlumbingSlitReference e he), T.PreservesPositiveLassos :=
  marked_plumbing_positive_chart e he

/-- Use the normalized cover-free motion on the selected covers.
Source: `marked_plumbing_positive_chart`. -/
def markedPlumbingPositiveChart (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) :
    CoverConfigurationTrivialization (markedPlumbingSelectedCover e he) (markedPlumbingSlitReference e he) :=
  (MarkedPlumbingPositiveChartProofs.sharedChart e he).val

example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) :
    (markedPlumbingPositiveChart e he).PreservesPositiveLassos :=
  (MarkedPlumbingPositiveChartProofs.sharedChart e he).property

set_option maxHeartbeats 400000 in
example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (t : ↥(Slit e))
    (y : (markedPlumbingSelectedCover e he (markedPlumbingSlitReference e he)).puncturedBase)
    (γ : Fin 20 → FundamentalGroup
      (markedPlumbingSelectedCover e he (markedPlumbingSlitReference e he)).puncturedBase y)
    (hL : ∀ j, ∃ L : PeripheralLasso
      (Set.range (markedPlumbingSelectedCover e he (markedPlumbingSlitReference e he)).branch) y
      ((markedPlumbingSelectedCover e he (markedPlumbingSlitReference e he)).branch j.rev),
      FundamentalGroup.fromPath ⟦L.loop⟧ = γ j)
    (hp : let E := (markedPlumbingPositiveChart e he).move t
      (List.ofFn (fun j ↦ FundamentalGroup.map ⟨E, E.continuous⟩ y (γ j))).prod = 1)
    (hu : let E := (markedPlumbingPositiveChart e he).move t
      ∀ (K : Type) [Group K] (v : Fin 20 → K), (List.ofFn v).prod = 1 →
        ∃! φ : FundamentalGroup (markedPlumbingSelectedCover e he t).puncturedBase (E y) →* K,
          ∀ j, φ (FundamentalGroup.map ⟨E, E.continuous⟩ y (γ j)) = v j) :
    ∃ D : GaloisCurveCover PrintedReflectionGroup 20,
      D.root = printedMonodromy ∧ D.branch = (markedPlumbingSelectedCover e he t).branch ∧
        NielsenPeripheralCoverExport.Retains D (fun _ _ _ ↦ True) := by
  let T := markedPlumbingPositiveChart e he
  let E := T.move t
  have hpositive : T.PreservesPositiveLassos :=
    (MarkedPlumbingPositiveChartProofs.sharedChart e he).property
  exact NielsenPeripheralCoverExport.ofPresentation (by decide) printedMonodromy
    printedMonodromy_nielsen printedMonodromy_nontrivial _ (markedPlumbingSelectedCover e he t).branch_injective
    (fun _ _ _ ↦ True) (E y) (fun j ↦ FundamentalGroup.map ⟨E, E.continuous⟩ y (γ j))
    hp hu
    (hper := fun j ↦ by
      obtain ⟨L, hγ⟩ := hL j
      rw [← hγ]
      exact hpositive t y j.rev L)
    trivial

end HodgeLean.Foundations.Program.G34Native
