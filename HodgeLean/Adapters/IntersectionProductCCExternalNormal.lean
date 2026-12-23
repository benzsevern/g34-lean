module

public import HodgeLean.Adapters.IntersectionProductCCDiag
public import HodgeLean.Adapters.KleimanProductCoordinate
public import HodgeLean.Adapters.KleimanProductChartClass

@[expose] public section

/-! # Normalization of the relative exterior product -/

noncomputable section
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular HodgeLean.RealDefs

open scoped ContDiff Manifold
namespace HodgeLean.Adapters

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Exterior products of normal-coordinate classes have the direct-sum complex orientation.
The coordinate maps need only be continuous; no submersion assumption enters this identity.
Source: Bott--Tu, *Differential Forms in Algebraic Topology*, §6, Thom classes of direct sums. -/
theorem a3cc2_relativeExternal_normalClass (Y : TopCat.{0}) (p q : ℕ)
    (f : C(Y, Fin p → ℂ)) (g : C(Y, Fin q → ℂ)) :
    a3cc2_relativeExternal Y (ccm17_zeroSupport Y p f) (ccm17_zeroSupport Y q g)
      (2 * p) (2 * q) (ccm17_normalClass Y p f) (ccm17_normalClass Y q g) =
    hc9kc_transport (Y := TopCat.of (Y × Y))
      (hc9kc_zeroSupport_append
        (f.comp (⟨Prod.fst, continuous_fst⟩ : C(Y × Y, Y))) (g.comp (⟨Prod.snd, continuous_snd⟩ : C(Y × Y, Y))))
      (by ring : 2 * (p + q) = 2 * p + 2 * q)
      (ccm17_normalClass (TopCat.of (Y × Y)) (p + q)
        (hc9k_appendCoordinates
          (f.comp (⟨Prod.fst, continuous_fst⟩ : C(Y × Y, Y))) (g.comp (⟨Prod.snd, continuous_snd⟩ : C(Y × Y, Y))))) := by
  have pullback (Z : TopCat.{0}) (c : ℕ) (a : C(Z, Y)) (b : C(Y, Fin c → ℂ)) :
      relativeCohomologyMap ℚ (2 * c)
        (ccm17_preimagePair Z Y a (ccm17_zeroSupport Y c b))
        (ccm17_normalClass Y c b) = ccm17_normalClass Z c (b.comp a) := by
    unfold ccm17_normalClass
    rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp]
    rfl
  unfold a3cc2_relativeExternal
  rw [pullback (TopCat.of (Y × Y)) p ⟨Prod.fst, continuous_fst⟩ f,
    pullback (TopCat.of (Y × Y)) q ⟨Prod.snd, continuous_snd⟩ g]
  exact hc9kc_product_general p (TopCat.of (Y × Y)) q
    (f.comp (⟨Prod.fst, continuous_fst⟩ : C(Y × Y, Y)))
    (g.comp (⟨Prod.snd, continuous_snd⟩ : C(Y × Y, Y)))

#print axioms a3cc2_relativeExternal_normalClass

/-- The supported comparison of a component restricts to its holomorphic normal-map class.
Source: SGA 1, Exposé XII, 3.1; Bott--Tu, *Differential Forms in Algebraic Topology*, §6. -/
theorem a3cc2_supportedComparison_chart (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    (p : ℕ) (x : X.left) (hx : Order.coheight x = p)
    (U : Opens (ComplexPoint X)) (f : C(U, Fin p → ℂ))
    (hzero : ∀ u : U, f u = 0 ↔ u.1 ∈ cycleComponentAnalyticClosedSupport X x)
    (hhol : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin p → ℂ) ω f)
    (hsub : ∀ u : U, f u = 0 →
      Function.Surjective (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin p → ℂ) f u)) :
    relativeCohomologyMap ℚ (2 * p)
      (ccm17_preimagePair (TopCat.of U) (TopCat.of (ComplexPoint X))
        ⟨Subtype.val, continuous_subtype_val⟩ (cycleComponentAnalyticClosedSupport X x))
      (ccm16_supportedComparison X (cycleComponentAnalyticClosedSupport X x) (2 * p)
        (cycleComponentSupportedInjectiveClass X x hx)) =
    relativeCohomologyMap ℚ (2 * p)
      (hc9k_normalCoordinatePair U (cycleComponentAnalyticClosedSupport X x) p f
        (fun u => (hzero u).mp)) (normalizedPointCoclass p) := by
  refine Eq.trans ?_ (hc9k_prime_supportedClass_chart_of_charts X d p x hx U f
    hzero hhol hsub)
  change (relativeCohomologyMap ℚ (2 * p)
    (ccm17_preimagePair (TopCat.of U) (TopCat.of (ComplexPoint X))
      ⟨Subtype.val, continuous_subtype_val⟩ (cycleComponentAnalyticClosedSupport X x))).comp
    (relativeCohomologyMap ℚ (2 * p) (ccm16_fullPairIso (TopCat.of (ComplexPoint X))
      (cycleComponentAnalyticClosedSupport X x)).hom)
    (supportedSingularClass X (cycleComponentAnalyticClosedSupport X x) (2 * p)
      (cycleComponentSupportedInjectiveClass X x hx)) = _
  rw [← relativeCohomologyMap_comp]
  rfl

#print axioms a3cc2_supportedComparison_chart

/-- For factors given by holomorphic submersions, the supported cup germ is the
relative cup of their normalized normal-map classes. No joint submersion is assumed.
Source: Bott--Tu, *Differential Forms in Algebraic Topology*, §6; relative cup naturality. -/
theorem a3cc2_supportedCup_germ_normalCharts (X : Over (Spec ↧ℂ))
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
      (ccm15_relativeCup (TopCat.of U)
        ((cycleComponentAnalyticClosedSupport X x).preimage continuous_subtype_val)
        ((cycleComponentAnalyticClosedSupport X y).preimage continuous_subtype_val)
        (2 * p) (2 * q)
        (relativeCohomologyMap ℚ (2 * p)
          (hc9k_normalCoordinatePair U (cycleComponentAnalyticClosedSupport X x) p f
            (fun u => (hfzero u).mp)) (normalizedPointCoclass p))
        (relativeCohomologyMap ℚ (2 * q)
          (hc9k_normalCoordinatePair U (cycleComponentAnalyticClosedSupport X y) q g
            (fun u => (hgzero u).mp)) (normalizedPointCoclass q))) := by
  rw [ccm17_supportedCup_germ X _ _ U,
    a3cc2_supportedComparison_chart X d p x hx U f hfzero hfhol hfsub,
    a3cc2_supportedComparison_chart X d q y hy U g hgzero hghol hgsub]

#print axioms a3cc2_supportedCup_germ_normalCharts

end HodgeLean.Adapters
