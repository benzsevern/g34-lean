module

public import HodgeLean.Foundations.Program.G34Native.PeripheralTwoPresentation
public import HodgeLean.Foundations.Program.G34Native.PeripheralLassoClassConjugacy

@[expose] public section

/-! # Exact peripheral classes for a two-puncture presentation -/

set_option maxHeartbeats 400000
noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

/-- With two punctures, positivity determines the exact based tuple once a presentation is given.
Source: Hatcher, Algebraic Topology, §1.3, the cyclic fundamental group of the
annulus; the proof uses cyclicity of the supplied universal presentation. -/
theorem peripheral_two_positive_tuple_eq (b : Fin 2 → OnePoint ℂ)
    (y : {z : OnePoint ℂ // z ∉ Set.range b})
    (δ γ : Fin 2 → FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y)
    (hp : (List.ofFn δ).reverse.prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin 2 → H),
      (List.ofFn v).reverse.prod = 1 →
      ∃! φ : FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y →* H,
        ∀ j, φ (δ j) = v j)
    (hδl : ∀ j, ∃ L : PeripheralLasso (Set.range b) y (b j),
      FundamentalGroup.fromPath ⟦L.loop⟧ = δ j)
    (hγl : ∀ j, ∃ L : PeripheralLasso (Set.range b) y (b j),
      FundamentalGroup.fromPath ⟦L.loop⟧ = γ j) : δ = γ := by
  letI := peripheral_two_presentation_cyclic δ hp hu
  letI := IsCyclic.commGroup (α := FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y)
  funext j
  obtain ⟨L, hL⟩ := hδl j
  obtain ⟨M, hM⟩ := hγl j
  rw [← hL, ← hM]
  exact isConj_iff_eq.mp (peripheral_lassos_isConj (Set.finite_range b) L M)

#print axioms peripheral_two_positive_tuple_eq

end HodgeLean.Foundations.Program.G34Native
