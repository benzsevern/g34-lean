module

public import HodgeLean.Foundations.Program.G34Native.MarkedSmoothingAtlasProofs
public import HodgeLean.Foundations.Program.G34Native.MarkedInteriorSmoothing

/-! Pull back the labelled branch evaluations from an original smoothing chart
with distinct marks off its coordinate divisors. The implication supplies the
neighbourhood and its slit configurations for the marked printed selector.
The original chart and its identification with the geometric degeneration
remain inputs. -/

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Positive coordinate powers pull the original ordered branch configurations
back to the positive slit, with the origin in the full pullback neighbourhood.
Source: G34 v1.5, Lemma 8.2 and Proposition 8.5; coordinate power base change. -/
theorem smoothing_atlas_pullback
    {n : ℕ} {Label : Type*}
    (U : TopologicalSpace.Opens (Fin n → ℂ)) (hU0 : (0 : Fin n → ℂ) ∈ U)
    (e : Fin n → ℕ) (he : ∀ j, 0 < e j)
    (ordered : U → Label → OnePoint ℂ)
    (hsmooth : ∀ u : U, (∀ j, u.val j ≠ 0) → Function.Injective (ordered u)) :
    (0 : Fin n → ℂ) ∈ smoothing_power_neighborhood U e ∧
      ∃ branch : {w : Fin n → ℂ // w ∈ smoothing_power_neighborhood U e ∧
          w ∈ boundary_positiveSlit n} → Label → OnePoint ℂ,
        (∀ t, Function.Injective (branch t)) ∧
        ∀ t, branch t = ordered ⟨fun j ↦ t.val j ^ e j, t.property.1⟩ :=
  smoothing_atlas_pullback_aux U hU0 e he ordered hsmooth

example
    (U : TopologicalSpace.Opens (Fin 17 → ℂ)) (hU0 : (0 : Fin 17 → ℂ) ∈ U)
    (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j)
    (ordered : U → Fin 20 → OnePoint ℂ)
    (hsmooth : ∀ u : U, (∀ j, u.val j ≠ 0) → Function.Injective (ordered u)) :
    let W := smoothing_power_neighborhood U e
    (0 : Fin 17 → ℂ) ∈ W ∧
      ∃ s : marked_smoothing_domain W → PrintedCoverIndex,
        ∀ t, (markedPrintedGeometricPrymFamily.cover (s t)).root = printedMonodromy ∧
          (markedPrintedGeometricPrymFamily.cover (s t)).branch =
            ordered ⟨fun j ↦ t.val j ^ e j, t.property.1⟩ := by
  obtain ⟨hW0, branch, distinct, hpull⟩ :=
    smoothing_atlas_pullback U hU0 e he ordered hsmooth
  obtain ⟨s, hmark⟩ :=
    marked_smoothing_select_indices (W := smoothing_power_neighborhood U e)
      (branch := branch) (distinct := distinct)
  exact ⟨hW0, s, fun t ↦
    ⟨(hmark t).1, (hmark t).2.trans (hpull t)⟩⟩

end HodgeLean.Foundations.Program.G34Native
