module

public import HodgeLean.Foundations.LefschetzOneOne.SequenceDefs

@[expose] public section

/-! # Integral coefficients and rational Weil divisors

The maps retain the constant-sheaf coefficient morphism and coefficientwise cycle conversion.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The integral-to-rational map on the actual degree-two sheaf cohomology.
Source: Voisin I, Theorem 11.32, passage from integral to rational classes. -/
def integralToRational (X : Over (Spec ↧ℂ)) : H^2(X; ℤ) →+ HQ X 2 :=
  Sheaf.H.map.{0} ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).map
    (AddCommGrpCat.ofHom (Int.castAddHom ℚ))) 2

example (X : Over (Spec ↧ℂ)) (c d : H^2(X; ℤ)) :
    integralToRational X (c + d) = integralToRational X c + integralToRational X d :=
  map_add _ _ _

/-- Integral Weil divisors are converted using the literal inclusion of coefficients.
Source: Hartshorne, Algebraic Geometry, II.6; Fulton, Intersection Theory, §1.3. -/
def rationalizeDivisor (X : Scheme) :
    AlgebraicCycle.weilDivisors X ℤ →+ rationalDivisors X where
  toFun D := ⟨D.1.mapRange (Int.castAddHom ℚ) (map_zero _), by
    intro z hz
    apply D.2
    intro h
    apply hz
    change (D.1 z : ℚ) = 0
    rw [h]
    rfl⟩
  map_zero' := by
    apply Subtype.ext
    ext z
    change ((0 : ℤ) : ℚ) = 0
    rfl
  map_add' D F := by
    apply Subtype.ext
    ext z
    change ((D.1 z + F.1 z : ℤ) : ℚ) = (D.1 z : ℚ) + (F.1 z : ℚ)
    exact Int.cast_add _ _

example (X : Scheme) (D : AlgebraicCycle.weilDivisors X ℤ) (z : X) :
    (rationalizeDivisor X D).1 z = (D.1 z : ℚ) := rfl

/-- Rescale the actual rational divisor, retaining its support restriction.
Source: Fulton, Intersection Theory, §1.3, rational coefficients. -/
def scaleDivisor (X : Scheme) (q : ℚ) (D : rationalDivisors X) : rationalDivisors X :=
  ⟨D.1.mapRange (fun r : ℚ ↦ q * r) (mul_zero q), by
    intro z hz
    apply D.2 z
    intro h
    apply hz
    change q * D.1 z = 0
    rw [h, mul_zero]⟩

example (X : Scheme) (q : ℚ) (D : rationalDivisors X) (z : X) :
    (scaleDivisor X q D).1 z = q * D.1 z := rfl

/-- Scaling the literal divisor scales its fixed cycle class by the same scalar.
Source: Fulton, Intersection Theory, §19.1, linearity of cycle classes. -/
theorem divisorClass_scale (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (q : ℚ) (D : rationalDivisors X.left) :
    divisorClass X (scaleDivisor X.left q D) = q • divisorClass X D := by
  change (∑ᶠ z : {z : X.left // Order.coheight z = 1},
    (q * D.1 z.1) • cycleComponentSheafClass X z.1 z.2) =
    q • (∑ᶠ z : {z : X.left // Order.coheight z = 1},
      D.1 z.1 • cycleComponentSheafClass X z.1 z.2)
  rw [smul_finsum]
  simp only [smul_smul]

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (D : rationalDivisors X.left) :
    divisorClass X (scaleDivisor X.left (2 : ℚ) D) = (2 : ℚ) • divisorClass X D :=
  divisorClass_scale X 2 D

end HodgeLean.Foundations.LefschetzOneOne.StageTwo
