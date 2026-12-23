module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ExteriorNormal

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular HodgeLean.RealDefs

theorem a3b5_relativeCup_normalPairs (Y : TopCat.{0}) (p q : ℕ)
    (f : C(Y, Fin p → ℂ)) (g : C(Y, Fin q → ℂ)) (S T : Closeds Y)
    (hS : ccm17_zeroSupport Y p f = S) (hT : ccm17_zeroSupport Y q g = T)
    (hf : ∀ a, f a = 0 → a ∈ S) (hg : ∀ a, g a = 0 → a ∈ T) :
    ccm15_relativeCup Y S T (2 * p) (2 * q)
      (relativeCohomologyMap ℚ (2 * p)
        (TopPair.ofSubsetHom (B := ({0} : Set (Fin p → ℂ))ᶜ) (TopCat.ofHom f)
          (fun a (ha : a ∈ (S : Set Y)ᶜ) h0 => ha (hf a h0))) (normalizedPointCoclass p))
      (relativeCohomologyMap ℚ (2 * q)
        (TopPair.ofSubsetHom (B := ({0} : Set (Fin q → ℂ))ᶜ) (TopCat.ofHom g)
          (fun a (ha : a ∈ (T : Set Y)ᶜ) h0 => ha (hg a h0))) (normalizedPointCoclass q)) =
    hc9kc_transport ((hc9kc_zeroSupport_append f g).trans (congrArg₂ (· ⊓ ·) hS hT))
      (by ring : 2 * (p + q) = 2 * p + 2 * q)
      (ccm17_normalClass Y (p + q) (hc9k_appendCoordinates f g)) := by
  subst S T
  exact hc9kc_product_general p Y q f g

theorem a3b5_transport_degree_cancel {Y : TopCat.{0}} {A B : Closeds Y}
    (hAB : A = B) {m n : ℕ} (h : m = n)
    (u : RelativeCohomology ℚ (TopPair.ofSubset (A : Set Y)ᶜ) n) :
    (h ▸ hc9kc_transport hAB h.symm u) = hc9kc_transport hAB rfl u := by
  cases h
  rfl

theorem a3b5_normalClass_transport (Y : TopCat.{0}) (p : ℕ)
    (f : C(Y, Fin p → ℂ)) (S : Closeds Y)
    (hS : ccm17_zeroSupport Y p f = S) (hf : ∀ a, f a = 0 → a ∈ S) :
    hc9kc_transport hS rfl (ccm17_normalClass Y p f) =
    relativeCohomologyMap ℚ (2 * p)
      (TopPair.ofSubsetHom (B := ({0} : Set (Fin p → ℂ))ᶜ) (TopCat.ofHom f)
        (fun a (ha : a ∈ (S : Set Y)ᶜ) h0 => ha (hf a h0))) (normalizedPointCoclass p) := by
  subst S
  rfl

#print axioms a3b5_normalClass_transport
#print axioms a3b5_transport_degree_cancel
#print axioms a3b5_relativeCup_normalPairs
end HodgeLean.Adapters
