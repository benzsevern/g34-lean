module

public import HodgeLean.Foundations.Program.G34Native.PeripheralCellOuterRealization
public import HodgeLean.Foundations.Program.G34Native.PeripheralUniformOrientation

@[expose] public section

/-! # Outer realization on the labelled punctured sphere -/

set_option maxHeartbeats 400000
noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

/-- One uniform orientation reversal of actual twist representatives preserves
 the subgroup of induced automorphisms used in outer realization. -/
theorem peripheral_outer_twist_orientation_subgroup {r : ℕ}
    {b : Fin r → OnePoint ℂ} {y : {z : OnePoint ℂ // z ∉ Set.range b}}
    {I : Type*} (twist : I → PeripheralBasedHomeomorph b y) (negative : Bool) :
    Subgroup.closure (Set.range (fun i =>
      if negative then ((twist i).inducedEquiv)⁻¹ else (twist i).inducedEquiv)) =
    Subgroup.closure (Set.range (fun i => (twist i).inducedEquiv)) :=
  peripheral_uniform_orientation_subgroup (fun i => (twist i).inducedEquiv) negative

/-- The peripheral outer action has a sphere representative retaining the regular point.
Only a single common inner conjugation is allowed for the entire group.
Source: Farb–Margalit, A Primer on Mapping Class Groups, Theorem 8.8,
and §4.2.1, surjectivity of the forgetful map at a marked regular point. -/
theorem peripheral_outer_automorphism_realization_aux {r : ℕ} (hr : 3 ≤ r)
    (b : Fin r → OnePoint ℂ) (hb : Function.Injective b)
    (y : {z : OnePoint ℂ // z ∉ Set.range b})
    (δ : Fin r → FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y)
    (hp : (List.ofFn δ).reverse.prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin r → H),
      (List.ofFn v).reverse.prod = 1 →
      ∃! φ : FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y →* H,
        ∀ j, φ (δ j) = v j)
    (hl : ∀ j, ∃ L : PeripheralLasso (Set.range b) y (b j),
      FundamentalGroup.fromPath ⟦L.loop⟧ = δ j)
    (α : FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y ≃*
      FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y)
    (hc : ∀ j, IsConj (δ j) (α (δ j))) :
    ∃ (E : PeripheralBasedHomeomorph b y)
      (g : FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y),
      ∀ x, α x = g * E.induced x * g⁻¹ := by
  exact peripheral_cell_outer_realization hr b hb y δ hl α hc

end HodgeLean.Foundations.Program.G34Native
