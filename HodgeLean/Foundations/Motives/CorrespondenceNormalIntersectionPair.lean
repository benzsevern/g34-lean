module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5NormalCup

@[expose] public section

/-! # Actual map from intersecting normal supports to the punctured normal space
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace HodgeLean.Adapters
open HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Appending the original ordered normal coordinates gives a map of the
actual intersection-complement pair.
Source: Bott--Tu, Differential Forms in Algebraic Topology, §6. -/
def normalIntersectionPair (X : TopCat.{0}) (p q : ℕ)
    (f : C(X, Fin p → ℂ)) (g : C(X, Fin q → ℂ)) :
    TopPair.ofSubset (X := X)
      ((ccm17_zeroSupport X p f ⊓ ccm17_zeroSupport X q g : Closeds X) : Set X)ᶜ ⟶
        puncturedPair ℂ (p + q) :=
  TopPair.ofSubsetHom (TopCat.ofHom (hc9k_appendCoordinates f g)) (by
    intro x hx hzero
    apply hx
    rw [← hc9kc_zeroSupport_append f g]
    exact hzero)

/-- The actual cup of the normal coclasses is the original normalized coclass
pulled back by the appended normal-coordinate map, with the original degree cast.
Source: Bott--Tu, §6; `a3b5_relativeCup_normalPairs_cast`. -/
theorem normalIntersectionPair_cup (X : TopCat.{0}) (p q : ℕ)
    (f : C(X, Fin p → ℂ)) (g : C(X, Fin q → ℂ)) :
    (show 2 * p + 2 * q = 2 * (p + q) by omega) ▸
      ccm15_relativeCup X (ccm17_zeroSupport X p f) (ccm17_zeroSupport X q g)
        (2 * p) (2 * q) (ccm17_normalClass X p f) (ccm17_normalClass X q g) =
      relativeCohomologyMap ℚ (2 * (p + q)) (normalIntersectionPair X p q f g)
        (normalizedPointCoclass (p + q)) := by
  exact a3b5_relativeCup_normalPairs_cast X p q f g _ _ rfl rfl
    (fun _ h => h) (fun _ h => h) (by
      intro x hx
      rw [← hc9kc_zeroSupport_append f g]
      exact hx) (by omega)

#print axioms normalIntersectionPair
#print axioms normalIntersectionPair_cup
end HodgeLean.Foundations.Motives
