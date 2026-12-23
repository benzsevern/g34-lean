module

public import HodgeLean.Foundations.Program.G34Native.PeripheralOuterInverse
public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalConstruction

@[expose] public section

/-! # Obtaining both signs from positive interval representatives -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Positive interval representatives supply every signed interval representative
by inversion of actual sphere maps and one common conjugator. -/
theorem peripheral_interval_realization_of_positive {r : ℕ} {b : Fin r → OnePoint ℂ}
    {y : {z : OnePoint ℂ // z ∉ Set.range b}}
    (δ : Fin r → FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y)
    (hp : (List.ofFn δ).reverse.prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin r → H),
      (List.ofFn v).reverse.prod = 1 →
      ∃! φ : FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y →* H,
        ∀ j, φ (δ j) = v j)
    (hpositive : ∀ t : PeripheralIntervalAction δ, t.negative = false →
      ∃ (E : PeripheralBasedHomeomorph b y)
        (g : FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y),
        ∀ x, t.hom x = g * E.induced x * g⁻¹)
    (s : PeripheralIntervalAction δ) :
    ∃ (E : PeripheralBasedHomeomorph b y)
      (g : FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y),
      ∀ x, s.hom x = g * E.induced x * g⁻¹ := by
  by_cases hs : s.negative = false
  · exact hpositive s hs
  obtain ⟨t, htl, htr, htn⟩ := peripheral_interval_action_exists δ hp hu
    s.left s.right s.ordered false
  obtain ⟨E, g, hE⟩ := hpositive t htn
  have hts : t.hom.comp s.hom = MonoidHom.id _ :=
    peripheral_interval_opposite_comp δ hp hu t s htl htr
      (fun he => hs (he.symm.trans htn))
  refine ⟨E.symm, (E.symm.induced g)⁻¹, ?_⟩
  exact peripheral_outer_inverse_formula s.hom t.hom hts E g hE

end HodgeLean.Foundations.Program.G34Native
