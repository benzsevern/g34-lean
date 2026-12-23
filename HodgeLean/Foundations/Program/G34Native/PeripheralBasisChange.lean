module

public import HodgeLean.Foundations.Program.G34Native.PeripheralAutomorphismRealization
public import HodgeLean.Foundations.Program.G34Native.PeripheralLassoClassConjugacy
public import HodgeLean.Foundations.Program.G34Native.PeripheralTwoBasisRigidity
public import HodgeLean.Foundations.Program.G34Native.PeripheralPresentationEquiv

@[expose] public section

/-! # Simultaneous based realization of a change of peripheral basis -/

set_option maxHeartbeats 400000
noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

/-- Two labelled positive peripheral presentations are related by one based homeomorphism.
The homeomorphism fixes the punctures individually and retains the actual base point.
Source: Farb–Margalit, A Primer on Mapping Class Groups, Theorem 8.8
(punctured Dehn–Nielsen–Baer), with the based-point adjustment; the two-puncture
case is the annulus case and is separate from the hyperbolic-surface theorem. -/
theorem peripheral_basis_change_aux {r : ℕ} (hr : 2 ≤ r)
    (b : Fin r → OnePoint ℂ) (hb : Function.Injective b)
    (y : {z : OnePoint ℂ // z ∉ Set.range b})
    (δ γ : Fin r → FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y)
    (hδp : (List.ofFn δ).reverse.prod = 1)
    (hγp : (List.ofFn γ).reverse.prod = 1)
    (hδu : ∀ (H : Type) [Group H] (v : Fin r → H),
      (List.ofFn v).reverse.prod = 1 →
      ∃! φ : FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y →* H,
        ∀ j, φ (δ j) = v j)
    (hγu : ∀ (H : Type) [Group H] (v : Fin r → H),
      (List.ofFn v).reverse.prod = 1 →
      ∃! φ : FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y →* H,
        ∀ j, φ (γ j) = v j)
    (hδl : ∀ j, ∃ L : PeripheralLasso (Set.range b) y (b j),
      FundamentalGroup.fromPath ⟦L.loop⟧ = δ j)
    (hγl : ∀ j, ∃ L : PeripheralLasso (Set.range b) y (b j),
      FundamentalGroup.fromPath ⟦L.loop⟧ = γ j) :
    ∃ E : PeripheralBasedHomeomorph b y, ∀ j, E.induced (δ j) = γ j := by
  obtain ⟨α, hα, _⟩ := peripheral_presentation_equiv δ γ hδp hγp hδu hγu
  have hc : ∀ j, IsConj (δ j) (α (δ j)) := by
    intro j
    obtain ⟨L, hL⟩ := hδl j
    obtain ⟨M, hM⟩ := hγl j
    rw [hα j, ← hL, ← hM]
    exact peripheral_lassos_isConj (Set.finite_range b) L M
  by_cases h3 : 3 ≤ r
  · obtain ⟨E, hE⟩ := peripheral_automorphism_realization_aux h3 b hb y δ hδp hδu hδl α hc
    exact ⟨E, fun j => (DFunLike.congr_fun hE (δ j)).trans (hα j)⟩
  · have hr2 : r = 2 := by omega
    subst r
    refine ⟨PeripheralBasedHomeomorph.refl b y, ?_⟩
    intro j
    rw [PeripheralBasedHomeomorph.refl_induced]
    exact congrFun (peripheral_two_positive_tuple_eq b y δ γ hδp hδu hδl hγl) j

#print axioms peripheral_basis_change_aux

end HodgeLean.Foundations.Program.G34Native
