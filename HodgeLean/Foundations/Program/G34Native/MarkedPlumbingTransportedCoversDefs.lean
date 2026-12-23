module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCoverSlitTransport
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingSlitPathDefs

@[expose] public section

noncomputable section
open Set Topology
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

local notation "Slit" e =>
  marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e)


/-- The all-ones parameter of the marked plumbing slit.
Source: `marked_plumbing_slit_indices`. -/
def markedPlumbingSlitReference (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) : ↥(Slit e) :=
  markedPlumbingBaseReference e

example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) : (markedPlumbingSlitReference e he).val = 1 := rfl

/-- The printed index at each parameter of the marked plumbing slit.
Source: `marked_plumbing_slit_indices`. -/
def markedPlumbingSlitIndex (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) : ↥(Slit e) → PrintedCoverIndex :=
  markedRootPlumbingSelector e

example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) :
    markedPlumbingSlitIndex e he (markedPlumbingSlitReference e he) = printedCoverBase :=
  marked_root_plumbing_selector_reference e (markedPlumbingBaseReference e).property

/-- Preservation of the positive loop class about the same ordered puncture.
Source: Hatcher, Algebraic Topology, §1.3, peripheral loops and change of basepoint. -/
def CoverConfigurationTrivialization.PreservesPositiveLassos
    {B G : Type} [TopologicalSpace B] [Group G] {r : ℕ}
    {D : B → GaloisCurveCover G r} {b₀ : B}
    (T : CoverConfigurationTrivialization D b₀) : Prop :=
  ∀ (t : B) (y : (D b₀).puncturedBase) (j : Fin r)
    (L : PeripheralLasso (Set.range (D b₀).branch) y ((D b₀).branch j)),
    ∃ M : PeripheralLasso (Set.range (D t).branch) (T.move t y) ((D t).branch j),
      FundamentalGroup.fromPath ⟦M.loop⟧ =
        FundamentalGroup.map ⟨T.move t, (T.move t).continuous⟩ y
          (FundamentalGroup.fromPath ⟦L.loop⟧)

example {B G : Type} [TopologicalSpace B] [Group G] {r : ℕ}
    {D : B → GaloisCurveCover G r} {b₀ : B}
    (T : CoverConfigurationTrivialization D b₀) (h : T.PreservesPositiveLassos)
    (t : B) (y : (D b₀).puncturedBase) (j : Fin r)
    (L : PeripheralLasso (Set.range (D b₀).branch) y ((D b₀).branch j)) :
    ∃ M : PeripheralLasso (Set.range (D t).branch) (T.move t y) ((D t).branch j),
      FundamentalGroup.fromPath ⟦M.loop⟧ =
        FundamentalGroup.map ⟨T.move t, (T.move t).continuous⟩ y
          (FundamentalGroup.fromPath ⟦L.loop⟧) :=
  h t y j L

/-- Restrict the existing marked printed covers to the chosen slit indices.
Source: `markedPrintedGeometricPrymFamily_cover` and `marked_plumbing_slit_indices`. -/
def markedPlumbingSelectedCover (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) :
    ↥(Slit e) → GaloisCurveCover PrintedReflectionGroup 20 :=
  fun t ↦ markedPrintedGeometricPrymFamily.cover (markedPlumbingSlitIndex e he t)

example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (t : ↥(Slit e)) :
    markedPlumbingSelectedCover e he t = markedPrintedGeometricPrymFamily.cover
      (markedPlumbingSlitIndex e he t) :=
  rfl

/-- The compact cover carries every transported reference generator with its original deck label.
Source: `NielsenPeripheralCoverExport.ofPresentation` and
`markedPrintedGeometricPrymFamily_slit_presentation`. -/
def MarkedPlumbingTransportedMarking (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j)
    (T : CoverConfigurationTrivialization (markedPlumbingSelectedCover e he) (markedPlumbingSlitReference e he))
    (F : ↥(Slit e) → GaloisCurveCover PrintedReflectionGroup 20) : Prop :=
  let b₀ := markedPlumbingSlitReference e he
  let D := markedPlumbingSelectedCover e he
  let D₀ := D b₀
  F b₀ = D₀ ∧
    (∀ t, (D t).root = (F t).root) ∧
    ∃ hb : ∀ t, (D t).branch = (F t).branch,
      ∃ U : CoverConfigurationTrivialization F b₀,
        (∀ t z, (U.move t z).val =
          (T.move t (Homeomorph.setCongr
            (congrArg (fun b : Fin 20 → OnePoint ℂ ↦ (Set.range b)ᶜ) (hb b₀).symm) z)).val) ∧
        ∃ (y : (F b₀).puncturedBase) (x : (F b₀).puncturedMap ⁻¹' {y})
          (γ : Fin 20 → FundamentalGroup (F b₀).puncturedBase y),
          (List.ofFn γ).prod = 1 ∧
          (∀ (K : Type) [Group K] (v : Fin 20 → K), (List.ofFn v).prod = 1 →
            ∃! φ : FundamentalGroup (F b₀).puncturedBase y →* K, ∀ j, φ (γ j) = v j) ∧
          (∀ j, (F b₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x (γ j) =
            MulOpposite.op ((F b₀).root j.rev)) ∧
          MarkedCoverSlitPresentation.ReferenceSlits (Set.range (F b₀).branch) y γ ∧
          ∀ t, ∃ x₁ : (F t).puncturedMap ⁻¹' {U.move t y}, ∀ j,
            (F t).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x₁
              (FundamentalGroup.map ⟨U.move t, (U.move t).continuous⟩ y (γ j)) =
            (F b₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x (γ j)

example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j)
    (T : CoverConfigurationTrivialization (markedPlumbingSelectedCover e he) (markedPlumbingSlitReference e he))
    (F : ↥(Slit e) → GaloisCurveCover PrintedReflectionGroup 20)
    (h : MarkedPlumbingTransportedMarking e he T F) :
    F (markedPlumbingSlitReference e he) = markedPlumbingSelectedCover e he (markedPlumbingSlitReference e he) :=
  h.1

end HodgeLean.Foundations.Program.G34Native
