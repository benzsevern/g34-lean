module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.CartierDefs
public import HodgeLean.Foundations.Library.Curves.CurveDivisors

@[expose] public section

/-! # Principal Cartier presentations on actual curves

A single meromorphic equation gives identity transition units even when its divisor is nonzero.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicGeometry TopologicalSpace
open HodgeLean.Foundations.Curves
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The Cartier presentation of the divisor of a nonzero rational function on a curve.
Source: Hartshorne, Algebraic Geometry, II.6, principal Cartier divisors. -/
def principalPresentation (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [SmoothOfRelativeDimension 1 X.hom] [IsProjective X.hom]
    [IsLocallyNoetherian X.left] [CompactSpace X.left]
    (f : X.left.functionField) (hf : f ≠ 0) : CartierPresentation X.left where
  transitions := principalTransitions X.left
  equation _ := f
  nonzero _ := hf
  ratio := by
    intro i j V hi hj hV
    letI := hV
    change X.left.germToFunctionField V (1 : Γ(X.left, V)) * f = f
    rw [map_one, one_mul]
  divisor := principalDivisor X.left f
  order _ x _ := principalDivisor_apply f hf x

example : (principalPresentation E cubicX CubicDivisor.cubicX_ne_zero).divisor =
    principalDivisor E.left cubicX := rfl

example : (principalPresentation E cubicX CubicDivisor.cubicX_ne_zero).equation () = cubicX := rfl

end HodgeLean.Foundations.LefschetzOneOne.StageTwo
