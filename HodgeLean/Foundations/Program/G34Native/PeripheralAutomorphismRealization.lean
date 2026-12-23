module

public import HodgeLean.Foundations.Program.G34Native.PeripheralBasedComposition
public import HodgeLean.Foundations.Program.G34Native.PeripheralOuterRealization
public import HodgeLean.Foundations.Program.G34Native.PeripheralPointPushing

@[expose] public section

/-! # Based realization of peripheral-preserving sphere automorphisms -/

set_option maxHeartbeats 400000
noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

/-- Realize a peripheral-preserving automorphism of a hyperbolic punctured sphere.
The inducing sphere homeomorphism fixes every named puncture and the actual base point.
Source: Farb–Margalit, A Primer on Mapping Class Groups, Theorem 8.8
(punctured Dehn–Nielsen–Baer), and the based-point adjustment by point pushing. -/
theorem peripheral_automorphism_realization_aux {r : ℕ} (hr : 3 ≤ r)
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
    ∃ E : PeripheralBasedHomeomorph b y, E.induced = α.toMonoidHom := by
  obtain ⟨E, g, hE⟩ :=
    peripheral_outer_automorphism_realization_aux hr b hb y δ hp hu hl α hc
  obtain ⟨P, hP⟩ := peripheral_point_pushing_aux hr b hb y g
  refine ⟨E.trans P, ?_⟩
  rw [PeripheralBasedHomeomorph.trans_induced]
  apply MonoidHom.ext
  intro x
  exact (hP (E.induced x)).trans (hE x).symm

#print axioms peripheral_automorphism_realization_aux

end HodgeLean.Foundations.Program.G34Native
