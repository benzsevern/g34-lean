module

public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalActions
public import HodgeLean.Foundations.Program.G34Native.PeripheralBasedComposition

@[expose] public section

/-! # Realizing a finite word with one common conjugator -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Outer representatives compose with one conjugator for the entire group.
Source: functoriality of the fundamental group; Hatcher, Algebraic Topology, §1.1. -/
theorem peripheral_outer_word_composition {r : ℕ} {b : Fin r → OnePoint ℂ}
    {y : {z : OnePoint ℂ // z ∉ Set.range b}}
    {δ : Fin r → FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y}
    (w : List (PeripheralIntervalAction δ))
    (hw : ∀ s ∈ w, ∃ (E : PeripheralBasedHomeomorph b y)
      (g : FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y),
      ∀ x, s.hom x = g * E.induced x * g⁻¹) :
    ∃ (E : PeripheralBasedHomeomorph b y)
      (g : FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y),
      ∀ x, peripheralActionWord w x = g * E.induced x * g⁻¹ := by
  induction w with
  | nil =>
      refine ⟨PeripheralBasedHomeomorph.refl b y, 1, ?_⟩
      intro x
      rw [PeripheralBasedHomeomorph.refl_induced]
      simp only [peripheralActionWord, MonoidHom.id_apply, one_mul, inv_one, mul_one]
  | cons s w ih =>
      obtain ⟨E, a, ha⟩ := hw s (List.mem_cons_self ..)
      obtain ⟨F, c, hc⟩ := ih (fun t ht => hw t (List.mem_cons_of_mem _ ht))
      refine ⟨F.trans E, a * E.induced c, ?_⟩
      intro x
      change s.hom (peripheralActionWord w x) = _
      rw [ha, hc, PeripheralBasedHomeomorph.trans_induced]
      simp only [map_mul, map_inv, MonoidHom.comp_apply]
      group

end HodgeLean.Foundations.Program.G34Native
