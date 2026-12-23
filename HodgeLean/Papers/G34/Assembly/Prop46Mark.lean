module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46MilneLowerDefs
public import HodgeLean.Foundations.Library.Abelian.OrderedProductHeadTailMarking

/-! # The marking of the coupled product and its marking equation (h46 unit HF-1)

`mark s` is the degree-one marking of the coupled product `P ⊗ B` (Prym head times the ordered
complement): the head coordinate pulled back along the first factor plus
`orderedProduct_one (Q₀ s)` of the tail coordinates pulled back along the second. `hmark s` is
the marking equation of `markedPower_cup_pullback` for `q := (markedMilneData s).proj`, with
`Prop46.MilneLower.lower s` from `Prop46MilneLowerDefs` (unit HF-3): pulling `mark s` back along `milneProj s` equals
`g32p_powerOne` of the lowered coordinates. It is the Künneth gluing
`orderedProduct_headTail_marking` at the factors `MilneLower.factor s`, since `milneProj s` is
`g32c_lower` of the rescaled projections `MilneLower.factorProj s` by definition, and
`MilneLower.lower s` is `orderedProduct_lower` of the same projections by definition.

Claimed: the marking equation for the explicit Milne package. Not claimed: any invariance
statement. -/

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeLean.Adapters HodgeLean.RealDefs
open HodgeLean.Foundations HodgeLean.Foundations.Program
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

open HodgeLean.Papers.G34

local notation "P₀" => markedPrintedGeometricPrymFamily.toPrymFamily

namespace Prop46

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The degree-one marking of the coupled product: the head coordinate pulled back along the first
factor, plus `orderedProduct_one` of the ordered complementary quotients applied to the tail
coordinates and pulled back along the second factor. Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2,
Proposition 4.6, Step 2 (checked against source); Birkenhake–Lange, Complex Abelian Varieties, 2nd
ed. (2004), §1.3 (citation not checked against the text); `orderedProduct_one`. -/
@[expose] public def mark (s : PrintedCoverIndex) :
    (∀ j : Fin (markedOrderedComplementCount + 1), ℂ ⊗[ℚ] HQ (MilneLower.factor s j).X 1) →ₗ[ℂ]
      ℂ ⊗[ℚ] HQ (coupledProduct s).X 1 :=
  orderedProduct_headTailOne (MilneLower.factor s)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The form of `mark s`: the head pullback along the first factor plus the pullback of
`orderedProduct_one (Q₀ s)` along the second.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source);
`orderedProduct_headTailOne`. -/
public theorem mark_apply (s : PrintedCoverIndex)
    (v : ∀ j : Fin (markedOrderedComplementCount + 1), ℂ ⊗[ℚ] HQ (MilneLower.factor s j).X 1) :
    mark s v =
      (homPullback (fst ((P₀).fiber s).X (complementProduct s).X) 1).baseChange ℂ (v 0) +
        (homPullback (snd ((P₀).fiber s).X (complementProduct s).X) 1).baseChange ℂ
          (orderedProduct_one (fun j => (markedComplementQuotient s j).Q)
            (fun j => v j.succ)) :=
  rfl

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The marking equation for the explicit Milne package: pulling `mark s` back along
`(markedMilneData s).proj` is `g32p_powerOne` of `MilneLower.lower s`.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source);
`orderedProduct_headTail_marking`, `milneProj`. -/
public theorem hmark (s : PrintedCoverIndex) :
    (homPullback (markedMilneData s).proj 1).baseChange ℂ ∘ₗ mark s =
      g32p_powerOne (MarkedOccurrenceData.jac s).X (markedOrderedComplementCount + 1) ∘ₗ
        MilneLower.lower s :=
  orderedProduct_headTail_marking (MarkedOccurrenceData.jac s) (MilneLower.factor s)
    (MilneLower.factorProj s)

end Prop46

#print axioms Prop46.mark
#print axioms Prop46.mark_apply
#print axioms Prop46.hmark

end HodgeLean.Foundations.Program.G34Native
