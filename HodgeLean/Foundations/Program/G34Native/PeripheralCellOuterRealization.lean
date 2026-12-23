module

public import HodgeLean.Foundations.Program.G34Native.PeripheralCellBasis
public import HodgeLean.Foundations.Program.G34Native.PeripheralCellIntervalRealization
public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalGeneration
public import HodgeLean.Foundations.Program.G34Native.PeripheralOuterWordComposition
public import HodgeLean.Foundations.Program.G34Native.PeripheralLassoClassConjugacy

@[expose] public section

/-! # Outer realization using a retained geometric cell basis -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Transfer peripheral conjugacy to the actual cell basis before generating the
outer action. The cells, lassos and presentation are selected together once.
Source: `peripheral_cell_basis_aux`; `peripheral_lassos_isConj`;
`peripheral_outer_word_composition`. -/
theorem peripheral_cell_outer_realization {r : ℕ} (hr : 3 ≤ r)
    (b : Fin r → OnePoint ℂ) (hb : Function.Injective b)
    (y : {z : OnePoint ℂ // z ∉ Set.range b})
    (δ : Fin r → FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y)
    (hl : ∀ j, ∃ L : PeripheralLasso (Set.range b) y (b j),
      FundamentalGroup.fromPath ⟦L.loop⟧ = δ j)
    (α : FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y ≃*
      FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y)
    (hc : ∀ j, IsConj (δ j) (α (δ j))) :
    ∃ (E : PeripheralBasedHomeomorph b y)
      (g : FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y),
      ∀ x, α x = g * E.induced x * g⁻¹ := by
  obtain ⟨γ, hpγ, huγ, hlγ, ⟨C⟩⟩ := peripheral_cell_basis_aux (by omega) b hb y
  have hγδ : ∀ j, IsConj (γ j) (δ j) := by
    intro j
    obtain ⟨L, hL⟩ := hlγ j
    obtain ⟨M, hM⟩ := hl j
    rw [← hL, ← hM]
    exact peripheral_lassos_isConj (Set.finite_range b) L M
  have hcγ : ∀ j, IsConj (γ j) (α (γ j)) := by
    intro j
    exact (hγδ j).trans ((hc j).trans (α.toMonoidHom.map_isConj (hγδ j)).symm)
  obtain ⟨w, a, ha⟩ := peripheral_interval_generation_aux hr γ hpγ huγ α hcγ
  obtain ⟨E, c, hE⟩ := peripheral_outer_word_composition w
    (fun s _ => peripheral_cell_interval_realization_aux hr b hb y γ hpγ huγ hlγ C s)
  refine ⟨E, a * c, ?_⟩
  intro x
  rw [ha, hE]
  group

end HodgeLean.Foundations.Program.G34Native
