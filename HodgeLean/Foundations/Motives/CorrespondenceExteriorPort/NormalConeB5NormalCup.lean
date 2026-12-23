module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5NormalPairs

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular HodgeLean.RealDefs

theorem a3b5_relativeCup_normalPairs_cast (Y : TopCat.{0}) (p q : ℕ)
    (f : C(Y, Fin p → ℂ)) (g : C(Y, Fin q → ℂ)) (S T : Closeds Y)
    (hS : ccm17_zeroSupport Y p f = S) (hT : ccm17_zeroSupport Y q g = T)
    (hf : ∀ a, f a = 0 → a ∈ S) (hg : ∀ a, g a = 0 → a ∈ T)
    (hfg : ∀ a, hc9k_appendCoordinates f g a = 0 → a ∈ (S ⊓ T : Closeds Y))
    (h : 2 * p + 2 * q = 2 * (p + q)) :
    (h ▸ ccm15_relativeCup Y S T (2 * p) (2 * q)
      (relativeCohomologyMap ℚ (2 * p)
        (TopPair.ofSubsetHom (B := ({0} : Set (Fin p → ℂ))ᶜ) (TopCat.ofHom f)
          (fun a (ha : a ∈ (S : Set Y)ᶜ) h0 => ha (hf a h0))) (normalizedPointCoclass p))
      (relativeCohomologyMap ℚ (2 * q)
        (TopPair.ofSubsetHom (B := ({0} : Set (Fin q → ℂ))ᶜ) (TopCat.ofHom g)
          (fun a (ha : a ∈ (T : Set Y)ᶜ) h0 => ha (hg a h0))) (normalizedPointCoclass q))) =
    relativeCohomologyMap ℚ (2 * (p + q))
      (TopPair.ofSubsetHom (B := ({0} : Set (Fin (p + q) → ℂ))ᶜ)
        (TopCat.ofHom (hc9k_appendCoordinates f g))
        (fun a (ha : a ∈ ((S ⊓ T : Closeds Y) : Set Y)ᶜ) h0 => ha (hfg a h0)))
      (normalizedPointCoclass (p + q)) := by
  rw [a3b5_relativeCup_normalPairs Y p q f g S T hS hT hf hg,
    a3b5_transport_degree_cancel]
  exact a3b5_normalClass_transport Y (p + q) (hc9k_appendCoordinates f g) (S ⊓ T)
    ((hc9kc_zeroSupport_append f g).trans (congrArg₂ (· ⊓ ·) hS hT)) hfg

#print axioms a3b5_relativeCup_normalPairs_cast
end HodgeLean.Adapters
