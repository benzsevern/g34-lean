module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.CartierPresentationAddition
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.MatchingProductSheaf

@[expose] public section

/-! Tensor multiplication of the actual divisor modules of Cartier sums. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open HodgeLean.Foundations.Curves.Picard.LineBundles
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Multiplication of matching coordinates identifies the actual tensor product with the module of the sum presentation.
Source: Hartshorne, Algebraic Geometry, II.6, Proposition 6.13; Matching.productIso. -/
def divisorLine_addIso {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]
    (P Q : CartierPresentation X) :
    tensor (divisorLine P).module (divisorLine Q).module ≅ (divisorLine (P.add Q)).module :=
  Matching.productIso P.transitions Q.transitions

#print axioms divisorLine_addIso
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
