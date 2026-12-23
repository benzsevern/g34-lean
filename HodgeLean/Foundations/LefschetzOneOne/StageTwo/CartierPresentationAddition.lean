module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.CartierDefs
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.CocycleProduct

@[expose] public section

/-! Addition of actual Cartier presentations on the intersection refinement of their covers. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Multiply actual local meromorphic equations to present the sum of their Weil divisors.
Source: Hartshorne, Algebraic Geometry, II.6, addition of Cartier divisors. -/
def CartierPresentation.add {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]
    (P Q : CartierPresentation X) : CartierPresentation X where
  transitions := P.transitions.product Q.transitions
  equation i := P.equation i.1 * Q.equation i.2
  nonzero i := mul_ne_zero (P.nonzero i.1) (Q.nonzero i.2)
  ratio := by
    intro i j V hi hj hV
    letI := hV
    change X.germToFunctionField V
      ((P.transitions.value i.1 j.1 V (hi.trans inf_le_left) (hj.trans inf_le_left) : Γ(X, V)) *
       (Q.transitions.value i.2 j.2 V (hi.trans inf_le_right) (hj.trans inf_le_right) : Γ(X, V))) *
      (P.equation i.1 * Q.equation i.2) = P.equation j.1 * Q.equation j.2
    rw [map_mul]
    calc
      _ = (X.germToFunctionField V
        (P.transitions.value i.1 j.1 V (hi.trans inf_le_left) (hj.trans inf_le_left)) * P.equation i.1) *
        (X.germToFunctionField V
        (Q.transitions.value i.2 j.2 V (hi.trans inf_le_right) (hj.trans inf_le_right)) * Q.equation i.2) := by ring
      _ = _ := by rw [P.ratio, Q.ratio]
  divisor := P.divisor + Q.divisor
  order := by
    intro i x hx
    change P.divisor.1 x + Q.divisor.1 x = X.ord (P.equation i.1 * Q.equation i.2) x
    rw [P.order i.1 x hx.1, Q.order i.2 x hx.2,
      Scheme.ord_mul (P.nonzero i.1) (Q.nonzero i.2)]

#print axioms CartierPresentation.add
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
