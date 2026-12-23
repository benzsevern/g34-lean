module

public import HodgeLean.Adapters.KleimanProductCoordinate

@[expose] public section

/-! # Literal pullback of original normal-coordinate coclasses -/
noncomputable section
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular
open HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Original normal-coordinate coclasses pull back along the original
inverse-image support pair, for arbitrary continuous maps. -/
theorem relativeNormalClass_preimage_pullback
    (Z X : TopCat.{0}) (p : ℕ) (a : C(Z, X)) (f : C(X, Fin p → ℂ)) :
    relativeCohomologyMap ℚ (2 * p)
      (ccm17_preimagePair Z X a (ccm17_zeroSupport X p f))
      (ccm17_normalClass X p f) = ccm17_normalClass Z p (f.comp a) := by
  unfold ccm17_normalClass
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp]
  rfl

/-- The identity normal-coordinate class is the original normalized point coclass. -/
theorem relativeNormalClass_identity (d : ℕ) :
    ccm17_normalClass (TopCat.of (Fin d → ℂ)) d (ContinuousMap.id (Fin d → ℂ)) = normalizedPointCoclass d := by
  change relativeCohomologyMap ℚ (2 * d) (𝟙 (puncturedPair ℂ d)) (normalizedPointCoclass d) = _
  rw [relativeCohomologyMap_id, LinearMap.id_apply]

end HodgeLean.Foundations.Motives
