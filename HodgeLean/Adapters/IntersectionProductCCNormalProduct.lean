module

public import HodgeLean.Adapters.IntersectionProductCCExternalNormal

@[expose] public section

/-! # The single normal map of a supported product -/

noncomputable section
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular HodgeLean.RealDefs
open scoped ContDiff Manifold

namespace HodgeLean.Adapters

set_option maxHeartbeats 400000
set_option maxRecDepth 4000
attribute [local irreducible] cycleComponentSupportedInjectiveClass
set_option backward.isDefEq.respectTransparency false

/-- Replacing the zero support by an equal support preserves the normal-map pullback.
Source: functoriality of relative cohomology for the identical map of complement pairs. -/
theorem a3cc2_normalClass_transport (Y : TopCat.{0}) (p : ℕ)
    (f : C(Y, Fin p → ℂ)) (S : Closeds Y)
    (hS : ccm17_zeroSupport Y p f = S) (hf : ∀ a, f a = 0 → a ∈ S) :
    hc9kc_transport hS rfl (ccm17_normalClass Y p f) =
    relativeCohomologyMap ℚ (2 * p)
      (TopPair.ofSubsetHom (B := ({0} : Set (Fin p → ℂ))ᶜ) (TopCat.ofHom f) (fun a (ha : a ∈ (S : Set Y)ᶜ) h0 =>
        ha (hf a h0))) (normalizedPointCoclass p) := by
  subst S
  rfl

#print axioms a3cc2_normalClass_transport

/-- The relative cup of normal-map pullbacks is the class of the combined normal map,
with the actual supports retained. No smoothness or transversality is required.
Source: Bott--Tu, *Differential Forms in Algebraic Topology*, §6, Thom classes of direct sums. -/
theorem a3cc2_relativeCup_normalPairs (Y : TopCat.{0}) (p q : ℕ)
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
  rw [← a3cc2_normalClass_transport Y p f S hS hf,
    ← a3cc2_normalClass_transport Y q g T hT hg]
  subst S T
  exact hc9kc_product_general p Y q f g

#print axioms a3cc2_relativeCup_normalPairs

/-- The supported cup germ in separate holomorphic normal charts is the pullback of
one normalized point class along the combined normal map. The combined map may be nontransverse.
Source: Bott--Tu, *Differential Forms in Algebraic Topology*, §6, Thom classes of direct sums. -/
theorem a3cc2_supportedCup_germ_normalMap (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    (p q : ℕ) (x y : X.left) (hx : Order.coheight x = p) (hy : Order.coheight y = q)
    (U : Opens (ComplexPoint X)) (f : C(U, Fin p → ℂ)) (g : C(U, Fin q → ℂ))
    (hfzero : ∀ u : U, f u = 0 ↔ u.1 ∈ cycleComponentAnalyticClosedSupport X x)
    (hgzero : ∀ u : U, g u = 0 ↔ u.1 ∈ cycleComponentAnalyticClosedSupport X y)
    (hfhol : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin p → ℂ) ω f)
    (hghol : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin q → ℂ) ω g)
    (hfsub : ∀ u : U, f u = 0 →
      Function.Surjective (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin p → ℂ) f u))
    (hgsub : ∀ u : U, g u = 0 →
      Function.Surjective (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin q → ℂ) g u))
    (a : ComplexPoint X) (ha : a ∈ U) :
    ccm5_supportGerm X
      (cycleComponentAnalyticClosedSupport X x ⊓ cycleComponentAnalyticClosedSupport X y)
      (2 * p + 2 * q) a
      (ccm16_supportedCup X (cycleComponentAnalyticClosedSupport X x)
        (cycleComponentAnalyticClosedSupport X y) (2 * p) (2 * q)
        (cycleComponentSupportedInjectiveClass X x hx)
        (cycleComponentSupportedInjectiveClass X y hy)) =
    supportRelativeCohomologyGerm (TopCat.of (ComplexPoint X))
      ((cycleComponentAnalyticClosedSupport X x ⊓ cycleComponentAnalyticClosedSupport X y :
        Closeds (ComplexPoint X)) : Set (ComplexPoint X)) (2 * p + 2 * q) U a ha
      (hc9kc_transport (Y := TopCat.of U)
        (A := ccm17_zeroSupport (TopCat.of U) (p + q) (hc9k_appendCoordinates f g))
        (B := (cycleComponentAnalyticClosedSupport X x).preimage continuous_subtype_val ⊓
          (cycleComponentAnalyticClosedSupport X y).preimage continuous_subtype_val)
        (m := 2 * (p + q)) (n := 2 * p + 2 * q)
        ((hc9kc_zeroSupport_append (Y := TopCat.of U) (p := p) (q := q) f g).trans
          (congrArg₂ (fun (A B : Closeds U) => A ⊓ B)
          (show ccm17_zeroSupport (TopCat.of U) p f =
              (cycleComponentAnalyticClosedSupport X x).preimage continuous_subtype_val from
            by ext u; exact hfzero u)
          (show ccm17_zeroSupport (TopCat.of U) q g =
              (cycleComponentAnalyticClosedSupport X y).preimage continuous_subtype_val from
            by ext u; exact hgzero u)))
        (by ring : 2 * (p + q) = 2 * p + 2 * q)
        (ccm17_normalClass (TopCat.of U) (p + q) (hc9k_appendCoordinates f g))) := by
  refine (a3cc2_supportedCup_germ_normalCharts X d p q x y hx hy U f g
    hfzero hgzero hfhol hghol hfsub hgsub a ha).trans ?_
  apply congrArg (supportRelativeCohomologyGerm (TopCat.of (ComplexPoint X))
    ((cycleComponentAnalyticClosedSupport X x ⊓ cycleComponentAnalyticClosedSupport X y :
      Closeds (ComplexPoint X)) : Set (ComplexPoint X)) (2 * p + 2 * q) U a ha)
  exact a3cc2_relativeCup_normalPairs (TopCat.of U) p q f g
    ((cycleComponentAnalyticClosedSupport X x).preimage continuous_subtype_val)
    ((cycleComponentAnalyticClosedSupport X y).preimage continuous_subtype_val)
    (by ext u; exact hfzero u) (by ext u; exact hgzero u)
    (fun u => (hfzero u).mp) (fun u => (hgzero u).mp)

#print axioms a3cc2_supportedCup_germ_normalMap

end HodgeLean.Adapters
