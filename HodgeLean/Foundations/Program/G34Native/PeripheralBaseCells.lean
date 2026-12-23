module

public import HodgeLean.Foundations.Program.G34Native.PeripheralCellBasis
public import HodgeLean.Foundations.Program.G34Native.PeripheralBasisChange
public import HodgeLean.Foundations.Program.G34Native.PeripheralBaseCellsTransport

@[expose] public section

/-! # A geometric sphere decomposition retaining the peripheral basis -/
set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- Realize a positive peripheral basis by sphere characteristic maps with the prescribed
cyclic incidence and exact adjacent-arc classes. This requires simultaneous realization,
not just independently positive lassos. The universal property and reversed product are
both retained. An explicit standard sphere model may be transported to these marks.
Source: Hatcher, Algebraic Topology, §§1.2, 2.2; Fried, Israel J. Math.
179 (2010), §§1.1–1.2; Farb–Margalit, A Primer on Mapping Class Groups,
Theorem 8.8 (Dehn–Nielsen–Baer realization, with punctures; r = 2 handled separately). -/
theorem peripheral_base_cells_aux {r : ℕ} (hr : 2 ≤ r)
    (b : Fin r → OnePoint ℂ) (hb : Function.Injective b)
    (y : {z : OnePoint ℂ // z ∉ Set.range b})
    (γ : Fin r → FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y)
    (hp : (List.ofFn γ).reverse.prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin r → H),
      (List.ofFn v).reverse.prod = 1 →
      ∃! φ : FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y →* H,
        ∀ j, φ (γ j) = v j)
    (hl : ∀ j, ∃ L : PeripheralLasso (Set.range b) y (b j),
      FundamentalGroup.fromPath ⟦L.loop⟧ = γ j) :
    Nonempty (PeripheralBaseCells b y γ) := by
  obtain ⟨δ, hδp, hδu, hδl, ⟨B⟩⟩ := peripheral_cell_basis_aux hr b hb y
  obtain ⟨E, hE⟩ := peripheral_basis_change_aux hr b hb y δ γ hδp hp hδu hu hδl hl
  have hγ : (fun i => E.induced (δ i)) = γ := funext hE
  rw [← hγ]
  exact ⟨B.transport E⟩

#print axioms peripheral_base_cells_aux
end HodgeLean.Foundations.Program.G34Native
