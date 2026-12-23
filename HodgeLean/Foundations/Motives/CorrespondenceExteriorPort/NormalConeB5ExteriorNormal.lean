module

public import HodgeLean.Adapters.KleimanProductCoordinate

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular HodgeLean.RealDefs

theorem a3b5_normalClass_pullback (T Y : TopCat.{0}) (c : ℕ)
    (a : C(T, Y)) (f : C(Y, Fin c → ℂ)) :
    relativeCohomologyMap ℚ (2 * c)
      (ccm17_preimagePair T Y a (ccm17_zeroSupport Y c f))
      (ccm17_normalClass Y c f) = ccm17_normalClass T c (f.comp a) := by
  unfold ccm17_normalClass
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp]
  rfl

theorem a3b5_relativeCup_normal_pullbacks (T Y Z : TopCat.{0}) (p q : ℕ)
    (a : C(T, Y)) (b : C(T, Z)) (f : C(Y, Fin p → ℂ)) (g : C(Z, Fin q → ℂ)) :
    ccm15_relativeCup T
      ((ccm17_zeroSupport Y p f).preimage a.continuous)
      ((ccm17_zeroSupport Z q g).preimage b.continuous) (2 * p) (2 * q)
      (relativeCohomologyMap ℚ (2 * p)
        (ccm17_preimagePair T Y a (ccm17_zeroSupport Y p f)) (ccm17_normalClass Y p f))
      (relativeCohomologyMap ℚ (2 * q)
        (ccm17_preimagePair T Z b (ccm17_zeroSupport Z q g)) (ccm17_normalClass Z q g)) =
    hc9kc_transport (hc9kc_zeroSupport_append (f.comp a) (g.comp b)) (by ring)
      (ccm17_normalClass T (p + q) (hc9k_appendCoordinates (f.comp a) (g.comp b))) := by
  rw [a3b5_normalClass_pullback, a3b5_normalClass_pullback]
  exact hc9kc_product_general p T q (f.comp a) (g.comp b)

#print axioms a3b5_relativeCup_normal_pullbacks
#print axioms a3b5_normalClass_pullback
end HodgeLean.Adapters
