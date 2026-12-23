module

public import HodgeLean.Adapters.CycleClassFlatPullbackDefs
public import HodgeLean.Adapters.LefschetzOneOneHodgeAbelianDefs
public import HodgeLean.Foundations.Library.Analytic.Analytification

@[expose] public section

/-! # Rational divisor realization on a projective complex variety

The cycle and its support remain literal project objects. No proposition packages a target.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.LefschetzOneOne

/-- Rational Weil divisors, as the additive subgroup of rational cycles supported in codimension one.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I, Theorem 11.32. -/
def rationalDivisors (X : Scheme) : AddSubgroup (AlgebraicCycle X ℚ) where
  carrier := {K | ∀ z, K z ≠ 0 → Order.coheight z = 1}
  zero_mem' := by simp
  neg_mem' := by
    intro K hK z hz
    exact hK z (by simpa using hz)
  add_mem' := by
    intro K L hK hL z hz
    by_cases h : K z = 0
    · apply hL z
      simpa [h] using hz
    · exact hK z h

example (X : Scheme) [DecidableEq X] (z : X) (hz : Order.coheight z = 1) :
    Function.locallyFinsuppWithin.single z (1 : ℚ) ∈ rationalDivisors X := by
  classical
  intro w hw
  by_cases h : w = z
  · simpa [h] using hz
  · exfalso
    exact hw (by simp [Function.locallyFinsuppWithin.single_apply, h])

/-- The rational divisor realization uses the project's codimension-one cycle class.
Source: Fulton, Intersection Theory, §19.1; Voisin I, Theorem 11.32. -/
def divisorClass (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (K : rationalDivisors X.left) : HQ X 2 :=
  ccm3_cycleClass X 1 K.1

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] : divisorClass X 0 = 0 := by
  change (∑ᶠ z : {z : X.left // Order.coheight z = 1},
    (0 : ℚ) • cycleComponentSheafClass X z.1 z.2) = 0
  simp only [zero_smul]
  exact finsum_zero

end HodgeLean.Foundations.LefschetzOneOne
