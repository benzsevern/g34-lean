module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardBaseCells
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardPresentation
public import HodgeLean.Foundations.Program.G34Native.PeripheralMarkedConfiguration
public import HodgeLean.Foundations.Program.G34Native.PeripheralCellBasisImage

@[expose] public section

/-! # Constructing a cell basis before prescribing its based classes -/

set_option maxHeartbeats 400000
noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

/-- Construct characteristic maps and a positive peripheral presentation on the same cuts.
The peripheral tuple is output data; no prescribed based tuple is an input.
Source: Hatcher, Algebraic Topology, §§1.2, 2.2, sphere cuts and the associated
presentation; Fried, Israel J. Math. 179 (2010), §§1.1–1.2. -/
theorem peripheral_cell_basis_aux {r : ℕ} (hr : 2 ≤ r)
    (b : Fin r → OnePoint ℂ) (hb : Function.Injective b)
    (y : {z : OnePoint ℂ // z ∉ Set.range b}) :
    ∃ δ : Fin r → FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y,
      (List.ofFn δ).reverse.prod = 1 ∧
      (∀ (H : Type) [Group H] (v : Fin r → H),
        (List.ofFn v).reverse.prod = 1 →
        ∃! φ : FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y →* H,
          ∀ j, φ (δ j) = v j) ∧
      (∀ j, ∃ L : PeripheralLasso (Set.range b) y (b j),
        FundamentalGroup.fromPath ⟦L.loop⟧ = δ j) ∧
      Nonempty (PeripheralBaseCells b y δ) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
  obtain ⟨e, heq, hy, he⟩ := peripheral_marked_configuration_aux
    (peripheralStandardBranch n) b (peripheral_standard_branch_injective n) hb
    (peripheralStandardBase n) y
  obtain ⟨hfinite, hl⟩ := peripheral_standard_presentation_aux n
  have hu := peripheral_standard_universal_of_free_finite n hfinite
  subst b
  have hy' : peripheralComplementHomeomorph (peripheralStandardBranch n) e
      (peripheralStandardBase n) = y := Subtype.ext hy
  have R := peripheral_cell_basis_image (peripheralStandardBranch n)
    (peripheralStandardBase n) (peripheralStandardTuple n)
    (peripheral_standard_tuple_product n) hu hl (peripheralStandardBaseCells n)
    e he
  rw [← hy']
  exact R

#print axioms peripheral_cell_basis_aux

end HodgeLean.Foundations.Program.G34Native
