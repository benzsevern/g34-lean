module

public import HodgeLean.Foundations.Program.G34Native.PeripheralTranslationGerms
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! # Three shears matching finite plane configurations -/
set_option maxHeartbeats 400000
noncomputable section
open Filter Topology
namespace HodgeLean.Foundations.Program.G34Native

/-- Configurations with distinct real coordinates can be matched by a plane
homeomorphism that is a translation near every labelled point. -/
theorem peripheral_separated_plane_configuration {ι : Type} [Fintype ι]
    (a b : ι → ℂ) (ha : Function.Injective (fun i => (a i).re))
    (hb : Function.Injective (fun i => (b i).re)) :
    ∃ e : ℂ ≃ₜ ℂ, ∀ i, e (a i) = b i ∧
      e =ᶠ[𝓝 (a i)] (fun z => z + (b i - a i)) := by
  classical
  let k (i : ι) : ℝ := (Fintype.equivFin ι i).val
  have hk : Function.Injective k := by
    intro i j hij
    apply (Fintype.equivFin ι).injective
    apply Fin.ext
    dsimp [k] at hij
    exact_mod_cast hij
  obtain ⟨f, hf⟩ := peripheral_finite_plateau (fun i => (a i).re) ha
    (fun i => k i - (a i).im)
  obtain ⟨g, hg⟩ := peripheral_finite_plateau k hk
    (fun i => (b i).re - (a i).re)
  obtain ⟨h, hh⟩ := peripheral_finite_plateau (fun i => (b i).re) hb
    (fun i => (b i).im - k i)
  let e₁ := peripheralVerticalShear f
  let e₂ := peripheralHorizontalShear g
  let e₃ := peripheralVerticalShear h
  have h₁im (i : ι) : (e₁ (a i)).im = k i := by
    change (a i).im + f (a i).re = k i
    rw [(hf i).eq_of_nhds]
    ring
  have h₂re (i : ι) : (e₂ (e₁ (a i))).re = (b i).re := by
    change (a i).re + g (e₁ (a i)).im = (b i).re
    rw [h₁im, (hg i).eq_of_nhds]
    ring
  refine ⟨(e₁.trans e₂).trans e₃, ?_⟩
  intro i
  let c₁ : ℂ := ((k i - (a i).im : ℝ) : ℂ) * Complex.I
  let c₂ : ℂ := (((b i).re - (a i).re : ℝ) : ℂ)
  let c₃ : ℂ := (((b i).im - k i : ℝ) : ℂ) * Complex.I
  have H₁ : e₁ =ᶠ[𝓝 (a i)] (fun z => z + c₁) :=
    peripheral_vertical_translation_germ f (a i) _ (hf i)
  have H₂ : e₂ =ᶠ[𝓝 (e₁ (a i))] (fun z => z + c₂) := by
    apply peripheral_horizontal_translation_germ g (e₁ (a i)) _
    simpa only [h₁im] using hg i
  have H₃ : e₃ =ᶠ[𝓝 (e₂ (e₁ (a i)))] (fun z => z + c₃) := by
    apply peripheral_vertical_translation_germ h (e₂ (e₁ (a i))) _
    simpa only [h₂re] using hh i
  have H₁₂ := peripheral_translation_germ_comp e₁ e₂ (a i) c₁ c₂ H₁ H₂
  have H := peripheral_translation_germ_comp (e₁.trans e₂) e₃ (a i)
    (c₁ + c₂) c₃ H₁₂ H₃
  have hc : (c₁ + c₂) + c₃ = b i - a i := by
    apply Complex.ext <;> simp [c₁, c₂, c₃] <;> ring
  rw [hc] at H
  refine ⟨?_, H⟩
  simpa only [add_sub_cancel] using H.eq_of_nhds

#print axioms peripheral_separated_plane_configuration
end HodgeLean.Foundations.Program.G34Native
