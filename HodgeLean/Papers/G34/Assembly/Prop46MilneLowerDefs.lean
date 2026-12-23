module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46Milne

/-! # The coordinatewise lowering map of the coupled product

`lower s` pulls a family of degree-one classes of the factors of the coupled product (the Prym head
at coordinate `0`, the ordered complementary quotients after it) back along the rescaled projections
of `markedMilneData s`, coordinate by coordinate, into `H¹(J; ℂ)^(r+1)` for the actual marked
Jacobian `J`: `lower s v j := (homPullback (projⱼ) 1).baseChange ℂ (v j)` with
`proj₀ := milneHeadProjScaled s` and `projⱼ₊₁ := milneTailProjScaled s j`. Shared by units HF-1 and
HF-3.

Definitions only. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Papers
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

open HodgeLean.Papers.G34

local notation "P₀" => markedPrintedGeometricPrymFamily.toPrymFamily

namespace Prop46.MilneLower

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The Prym head of the coupled product as an abelian variety (coordinate `0`).
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source). -/
@[expose] public def headFactor (s : PrintedCoverIndex) : AbelianQuotient.Variety :=
  ⟨((P₀).fiber s).X, ((P₀).fiber s).grp, ((P₀).fiber s).comm, ((P₀).fiber s).integral,
    ((P₀).fiber s).smooth, ((P₀).fiber s).projective⟩

example (s : PrintedCoverIndex) : (headFactor s).X = ((P₀).fiber s).X := rfl

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The factors of the coupled product in order: the Prym head, then the ordered complementary
quotients.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source). -/
@[expose] public def factor (s : PrintedCoverIndex) :
    Fin (markedOrderedComplementCount + 1) → AbelianQuotient.Variety :=
  Fin.cons (headFactor s) fun j => (markedComplementQuotient s j).Q

example (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount) :
    factor s j.succ = (markedComplementQuotient s j).Q := rfl

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The rescaled projections of the actual marked Jacobian onto the factors:
`proj₀ = milneHeadProjScaled s`, `projⱼ₊₁ = milneTailProjScaled s j`.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2, `π_{Y'}` at the common
denominator (checked against source). -/
@[expose] public def factorProj (s : PrintedCoverIndex) :
    ∀ j, (MarkedOccurrenceData.jac s).X ⟶ (factor s j).X :=
  Fin.cons (α := fun j => (MarkedOccurrenceData.jac s).X ⟶ (factor s j).X)
    (milneHeadProjScaled s) (milneTailProjScaled s)

example (s : PrintedCoverIndex) : factorProj s 0 = milneHeadProjScaled s := rfl

example (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount) :
    factorProj s j.succ = milneTailProjScaled s j := rfl

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The coordinatewise pullback of factor classes along the rescaled projections into
`H¹(J; ℂ)^(r+1)`: `lower s v j = (homPullback (factorProj s j) 1).baseChange ℂ (v j)`.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2, `π^*` factor by factor
(checked against source); Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), §1.3
(citation not checked against the text). -/
@[expose] public def lower (s : PrintedCoverIndex) :
    (∀ j : Fin (markedOrderedComplementCount + 1), ℂ ⊗[ℚ] HQ (factor s j).X 1) →ₗ[ℂ]
      (Fin (markedOrderedComplementCount + 1) → ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1) :=
  LinearMap.pi fun j => (homPullback (factorProj s j) 1).baseChange ℂ ∘ₗ LinearMap.proj j

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The pointwise formula of `lower`. Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6,
Step 2 (checked against source). -/
public theorem lower_apply (s : PrintedCoverIndex)
    (v : ∀ j : Fin (markedOrderedComplementCount + 1), ℂ ⊗[ℚ] HQ (factor s j).X 1)
    (j : Fin (markedOrderedComplementCount + 1)) :
    lower s v j = (homPullback (factorProj s j) 1).baseChange ℂ (v j) := rfl

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
example (s : PrintedCoverIndex)
    (v : ∀ j : Fin (markedOrderedComplementCount + 1), ℂ ⊗[ℚ] HQ (factor s j).X 1) :
    lower s v 0 = (homPullback (milneHeadProjScaled s) 1).baseChange ℂ (v 0) := rfl

end Prop46.MilneLower

#print axioms Prop46.MilneLower.headFactor
#print axioms Prop46.MilneLower.factor
#print axioms Prop46.MilneLower.factorProj
#print axioms Prop46.MilneLower.lower
#print axioms Prop46.MilneLower.lower_apply

end HodgeLean.Foundations.Program.G34Native
