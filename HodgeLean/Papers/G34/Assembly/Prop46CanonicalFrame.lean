module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46
public import HodgeLean.Foundations.AbelianQuotient.ScaledProjectorEquivariance
public import HodgeLean.Foundations.Library.Curves.CyclotomicNumeratorDeck

/-!
# Deck-stable ordered complements and the signed frame action

The ordered complements on the marked family are the images of the complementary numerators
`[|H′|] - N₀e′` (`markedOrderedComplements`). The deck maps of each term's subgroup preserve
their rational `H¹` restriction kernels, so the deck pullback of a subgroup element descends
to a unique operator on `H¹` of each selected quotient. A signed frame built on that operator
satisfies `deck_intertwines` by construction, and the generator, root and primitivity fields
have a canonical choice. The eigenspace basis stays an input.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open scoped CategoryTheory.MonObj TensorProduct BigOperators

namespace HodgeLean.Foundations.Program.G34Native

open HodgeLean.Papers.G34 MarkedSupplierProjectors

set_option quotPrecheck false in
local notation "Q₀" => (fun (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount) =>
  (markedComplementQuotient s j).Q)
set_option quotPrecheck false in
local notation "m₀" => (fun (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount) =>
  ((OrderedSupplierRank.chart (markedOrderedComplementEquiv j).1).m.totient - 1) *
    rank s (markedOrderedComplementEquiv j).1)
set_option quotPrecheck false in
local notation "row(" j ")" => (markedOrderedComplementEquiv j).1
set_option quotPrecheck false in
local notation "order(" j ")" => (OrderedSupplierRank.chart (row(j))).m

namespace Prop46

/-- The canonical complement is the image of the complementary numerator of the copy's term.
Source: G34 v1.5, §4.2, Proposition 4.6, Step 2, TeX lines 304-305 of
weil-qsqrt3-v1.5.tex (checked against source). -/
public theorem markedOrderedComplements_eq (s : PrintedCoverIndex)
    (k : SignedCopies support expansion.weight) :
    markedOrderedComplements s k = AbelianQuotient.imageSubvariety
      (AbelianQuotient.projectorDifference (MarkedOccurrenceData.numerator s k.1)
        (Nat.card (expansion.subgroup k.1.val))) := rfl

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The deck maps of the term's subgroup preserve the rational H¹ restriction kernel of the
canonical complement. Source: G34 v1.5, §4.2, Proposition 4.6, Step 2 (`U` commutes with `ℚ[G]`, so
it preserves each `H¹(Y′) = e′H¹(J(C))`), TeX lines 304-305 of weil-qsqrt3-v1.5.tex (checked against
source); `AbelianQuotient.projectorDifference_kernel_stable`,
`CyclotomicNumeratorDeck.deck_comm_numerator`. -/
public theorem markedOrderedComplements_kernel_deck_stable (s : PrintedCoverIndex)
    (k : SignedCopies support expansion.weight) {g : PrintedReflectionGroup}
    (hg : g ∈ expansion.subgroup k.1.val) {x : HQ (MarkedOccurrenceData.jac s).X 1}
    (hx : x ∈ LinearMap.ker (homPullback (markedOrderedComplements s k).inclusion.hom 1)) :
    homPullback (curveJacobianAlgebraicDeck (markedPrintedGeometricPrymFamily.cover s).C
        (markedPrintedGeometricPrymFamily.cover s).holomorphic_action g).hom 1 x ∈
      LinearMap.ker (homPullback (markedOrderedComplements s k).inclusion.hom 1) :=
  AbelianQuotient.projectorDifference_kernel_stable (MarkedOccurrenceData.numerator s k.1) _ _
    (CyclotomicNumeratorDeck.deck_comm_numerator _ _ _ hg) hx

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The selected quotient pulls back injectively onto the restriction kernel of the complement.
Source: `AbelianQuotient.quotient_h1`, `marked_p2a2_complement_quotient_surjective_actual` and
`marked_p2a3_complement_quotient_kernel_actual`. -/
public theorem markedComplementQuotient_h1 (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount) :
    Function.Injective (homPullback (markedComplementQuotient s j).map.hom 1) ∧
      LinearMap.range (homPullback (markedComplementQuotient s j).map.hom 1) =
        LinearMap.ker (homPullback
          (markedOrderedComplements s (markedOrderedComplementEquiv j)).inclusion.hom 1) :=
  AbelianQuotient.quotient_h1 (markedComplementQuotient s j)
    (marked_p2a2_complement_quotient_surjective_actual s j)
    (marked_p2a3_complement_quotient_kernel_actual s j)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The deck pullback of a subgroup element maps quotient classes to quotient classes.
Source: `markedOrderedComplements_kernel_deck_stable` and `markedComplementQuotient_h1`. -/
public theorem markedComplementQuotient_deck_range (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount) (g : expansion.subgroup (row(j)))
    (w : HQ (markedComplementQuotient s j).Q.X 1) :
    homPullback (curveJacobianAlgebraicDeck (markedPrintedGeometricPrymFamily.cover s).C
        (markedPrintedGeometricPrymFamily.cover s).holomorphic_action g.val).hom 1
        (homPullback (markedComplementQuotient s j).map.hom 1 w) ∈
      LinearMap.range (homPullback (markedComplementQuotient s j).map.hom 1) := by
  rw [(markedComplementQuotient_h1 s j).2]
  apply markedOrderedComplements_kernel_deck_stable s _ g.property
  rw [← (markedComplementQuotient_h1 s j).2]
  exact ⟨w, rfl⟩

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The deck action of a subgroup element on rational H¹ of the selected quotient: the deck
pullback on the marked Jacobian, descended through the injective quotient pullback.
Source: G34 v1.5, §4.2, Proposition 4.6, Step 2 (`ι^*` and `π^*` are `U`-equivariant),
TeX line 305 of weil-qsqrt3-v1.5.tex (checked against source);
`AbelianQuotient.descendedAction`. -/
@[expose] public def markedComplementDeckAction (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount) (g : expansion.subgroup (row(j))) :
    Module.End ℚ (HQ (markedComplementQuotient s j).Q.X 1) :=
  AbelianQuotient.descendedAction (homPullback (markedComplementQuotient s j).map.hom 1)
    (markedComplementQuotient_h1 s j).1
    (homPullback (curveJacobianAlgebraicDeck (markedPrintedGeometricPrymFamily.cover s).C
      (markedPrintedGeometricPrymFamily.cover s).holomorphic_action g.val).hom 1)
    (markedComplementQuotient_deck_range s j g)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The quotient deck action intertwines the deck pullback through the quotient pullback.
Source: `markedComplementDeckAction` and `AbelianQuotient.descendedAction_spec`. -/
public theorem markedComplementDeckAction_spec (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount) (g : expansion.subgroup (row(j))) :
    homPullback (curveJacobianAlgebraicDeck (markedPrintedGeometricPrymFamily.cover s).C
        (markedPrintedGeometricPrymFamily.cover s).holomorphic_action g.val).hom 1 ∘ₗ
        homPullback (markedComplementQuotient s j).map.hom 1 =
      homPullback (markedComplementQuotient s j).map.hom 1 ∘ₗ
        markedComplementDeckAction s j g :=
  AbelianQuotient.descendedAction_spec _ _ _ _

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The quotient deck action is the only rational operator with the intertwining property.
Source: `AbelianQuotient.descendedAction_unique`. -/
public theorem markedComplementDeckAction_unique (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount) (g : expansion.subgroup (row(j)))
    (M : Module.End ℚ (HQ (markedComplementQuotient s j).Q.X 1))
    (hM : homPullback (curveJacobianAlgebraicDeck (markedPrintedGeometricPrymFamily.cover s).C
        (markedPrintedGeometricPrymFamily.cover s).holomorphic_action g.val).hom 1 ∘ₗ
        homPullback (markedComplementQuotient s j).map.hom 1 =
      homPullback (markedComplementQuotient s j).map.hom 1 ∘ₗ M) :
    M = markedComplementDeckAction s j g :=
  AbelianQuotient.descendedAction_unique _ _ _ _ M hM

/-- A subgroup element whose character value is a primitive root of the character's order.
Source: G34 v1.5, §4.1 (`χ` has order `m` and `F_χ = ℚ(ζ_m)`), checked against source;
`CyclotomicNumeratorDeck.exists_primitive_value`. -/
public def canonicalGenerator (j : Fin markedOrderedComplementCount) :
    expansion.subgroup (row(j)) :=
  (CyclotomicNumeratorDeck.exists_primitive_value (expansion.character (row(j)))).choose

/-- The character value of the canonical generator is primitive of the chart order.
Source: `canonicalGenerator` and `OrderedSupplierRank.chart`. -/
public theorem canonicalGenerator_primitive (j : Fin markedOrderedComplementCount) :
    IsPrimitiveRoot ((expansion.character (row(j)) (canonicalGenerator j) : ℂˣ) : ℂ)
      (order(j)) :=
  (CyclotomicNumeratorDeck.exists_primitive_value (expansion.character (row(j)))).choose_spec

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The signed frame on the canonical complements: the action of each quotient is the
complexified deck action of the canonical generator, and the root is its character value.
Only the eigenspace basis is an input.
Source: G34 v1.5, §4.2, Proposition 4.6, Spaces, classes and degrees and Step 2, TeX lines
289 and 304-305 of weil-qsqrt3-v1.5.tex (checked against source). -/
@[expose] public def SignedFrame.ofCanonical
    (basis : ∀ s j, Module.Basis (Fin (m₀ s j)) ℂ
      ↥(show Submodule ℂ (ℂ ⊗[ℚ] HQ (Q₀ s j).X 1) from
        ⨆ t : {t : (ZMod (order(j)))ˣ // t.val ≠
            (if 0 ≤ expansion.weight (row(j)).val then -1 else 1)},
          Module.End.eigenspace
            ((markedComplementDeckAction s j (canonicalGenerator j)).baseChange ℂ)
            (((expansion.character (row(j)) (canonicalGenerator j) : ℂˣ) : ℂ) ^
              (t.val.val).val))) :
    SignedFrame where
  action s j := (markedComplementDeckAction s j (canonicalGenerator j)).baseChange ℂ
  generator := canonicalGenerator
  root j := ((expansion.character (row(j)) (canonicalGenerator j) : ℂˣ) : ℂ)
  root_eq _ := rfl
  primitive := canonicalGenerator_primitive
  deck_intertwines s j := by
    dsimp only
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
    exact congrArg (LinearMap.baseChange ℂ)
      (markedComplementDeckAction_spec s j (canonicalGenerator j))
  basis := basis

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The action of the canonical frame is the complexified quotient deck action.
Source: `SignedFrame.ofCanonical`. -/
public theorem SignedFrame.ofCanonical_action
    (basis : ∀ s j, Module.Basis (Fin (m₀ s j)) ℂ
      ↥(show Submodule ℂ (ℂ ⊗[ℚ] HQ (Q₀ s j).X 1) from
        ⨆ t : {t : (ZMod (order(j)))ˣ // t.val ≠
            (if 0 ≤ expansion.weight (row(j)).val then -1 else 1)},
          Module.End.eigenspace
            ((markedComplementDeckAction s j (canonicalGenerator j)).baseChange ℂ)
            (((expansion.character (row(j)) (canonicalGenerator j) : ℂˣ) : ℂ) ^
              (t.val.val).val)))
    (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount) :
    (SignedFrame.ofCanonical basis).action s j =
      (markedComplementDeckAction s j (canonicalGenerator j)).baseChange ℂ := rfl

#print axioms markedOrderedComplements_kernel_deck_stable
#print axioms markedComplementQuotient_h1
#print axioms markedComplementDeckAction_spec
#print axioms markedComplementDeckAction_unique
#print axioms canonicalGenerator_primitive
#print axioms SignedFrame.ofCanonical
#print axioms SignedFrame.ofCanonical_action

end Prop46

end HodgeLean.Foundations.Program.G34Native
