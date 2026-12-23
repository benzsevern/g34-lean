module

public import HodgeLean.Papers.G34.MarkedSignedOccurrenceDegreesDefs
public import HodgeLean.Papers.G34.MarkedOccurrenceQuotientWiringProofs
import HodgeLean.Papers.G34.MarkedPrimitiveImageCount
import HodgeLean.Foundations.Program.G34Native.MarkedSupplierProjectorsChecks

/-!
On the printed marked fibres, the implication from the retained signed occurrences
and the chosen ordered complements and quotients gives a positive dimension and
rank at the printed base. The actual marked return comparisons are not proved in this file. -/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G34Native HodgeLean.RealDefs
open scoped BigOperators CategoryTheory.MonObj

namespace HodgeLean.Papers.G34
open MarkedSupplierProjectors

local notation "Copies" => SignedCopies support expansion.weight
local notation "J" => MarkedOccurrenceData.jac
local notation "S" => (fun s b => AbelianQuotient.imageSubvariety (MarkedOccurrenceData.numerator s b))

local notation "orderedKernels" => (fun s j =>
  markedOrderedComplements s (markedOrderedComplementEquiv j))

/-- Addition of the marked numerator image and its selected complement is an isogeny.
Source: G34 v1.5, §4.2, Proposition 4.6 (checked against source). -/
public theorem markedOrderedComplements_addition_isogeny
    (s : PrintedCoverIndex) (k : Copies) :
    ccm2_IsogenyOnPoints (AbelianQuotient.additionMap (S s k.1) (markedOrderedComplements s k)) :=
  markedOrderedComplements_addition_isogeny_aux s k

/-- The surjectivity input for the quotient dimension formula on every marked fibre and copy.
Source: G34 v1.5, §4.2, Proposition 4.6 (checked against source). -/
public theorem marked_p2a2_complement_quotient_surjective_actual
    (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount) :
    Function.Surjective (Point.map (markedComplementQuotient s j).map.hom) :=
  marked_p2a2_complement_quotient_surjective_actual_aux s j

/-- The kernel input for the quotient dimension formula on every marked fibre and copy.
Source: G34 v1.5, §4.2, Proposition 4.6 (checked against source). -/
public theorem marked_p2a3_complement_quotient_kernel_actual
    (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount) :
    {x : ComplexPoint (J s).X | Point.map (markedComplementQuotient s j).map.hom x = 1} =
      Set.range (Point.map (orderedKernels s j).inclusion.hom) :=
  marked_p2a3_complement_quotient_kernel_actual_aux s j

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The quotient dimension of each retained signed copy on the actual marked family.
Source: G34 v1.5, Proposition 4.6, Spaces, classes and degrees (checked against source). -/
public theorem markedComplementQuotient_dim (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount) :
    2 * TopologicalSpace.dim (markedComplementQuotient s j).Q.X.left =
      (OrderedSupplierRank.chart (markedOrderedComplementEquiv j).1).m.totient *
        rank s (markedOrderedComplementEquiv j).1 :=
  markedComplementQuotient_dim_aux s j

/-- The doubled sum of quotient dimensions counts all signed copies.
Source: G34 v1.5, Proposition 4.6, Spaces, classes and degrees (checked against source). -/
public theorem markedComplementQuotient_total_dim (s : PrintedCoverIndex) :
    2 * ∑ j : Fin markedOrderedComplementCount,
      TopologicalSpace.dim (markedComplementQuotient s j).Q.X.left =
    ∑ j : Fin markedOrderedComplementCount,
      (OrderedSupplierRank.chart (markedOrderedComplementEquiv j).1).m.totient *
        rank s (markedOrderedComplementEquiv j).1 :=
  markedComplementQuotient_total_dim_aux s

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The selected family contains a positive-dimensional quotient at the printed base.
Source: G34 v1.5, §4.2, Proposition 4.6 (checked against source). -/
public theorem markedComplementQuotient_positive_actual :
    ∃ j : Fin markedOrderedComplementCount,
      0 < TopologicalSpace.dim (markedComplementQuotient printedCoverBase j).Q.X.left :=
  markedComplementQuotient_positive_actual_aux

#print axioms marked_p2a2_complement_quotient_surjective_actual
#print axioms marked_p2a3_complement_quotient_kernel_actual
#print axioms markedComplementQuotient_dim
#print axioms markedComplementQuotient_total_dim
#print axioms markedComplementQuotient_positive_actual

/-- A retained signed occurrence at the printed base has positive quotient dimension and rank.
Source: G34 v1.5, §4.1 and §4.2, Proposition 4.6 (checked against source). -/
public theorem markedOccurrenceQuotientNonzero :
    ∃ (r : ℕ) (e : Fin r ≃ Copies) (N : ∀ s, Copies → AbelianQuotient.Subvariety (J s))
      (j : Fin r),
      let q := (ordered_complement_quotients_of_subvarieties J (fun s k => N s (e k))).choose
      0 < TopologicalSpace.dim (q printedCoverBase j).Q.X.left ∧
      0 < rank printedCoverBase (e j).1 :=
  markedOccurrenceQuotientNonzero_aux

example :
    ∃ (r : ℕ) (e : Fin r ≃ Copies) (N : ∀ s, Copies → AbelianQuotient.Subvariety (J s))
      (j : Fin r),
      let q := (ordered_complement_quotients_of_subvarieties J (fun s k => N s (e k))).choose
      Function.Surjective (Point.map (q printedCoverBase j).map.hom) ∧
      {x : ComplexPoint (J printedCoverBase).X | Point.map (q printedCoverBase j).map.hom x = 1} =
        Set.range (Point.map (N printedCoverBase (e j)).inclusion.hom) ∧
      TopologicalSpace.dim (q printedCoverBase j).Q.X.left ≠ 0 := by
  obtain ⟨r, e, N, j, hd, _⟩ := markedOccurrenceQuotientNonzero
  let quotients := ordered_complement_quotients_of_subvarieties J (fun s k => N s (e k))
  exact ⟨r, e, N, j, quotients.choose_spec.1 printedCoverBase j,
    quotients.choose_spec.2.1 printedCoverBase j, Nat.ne_of_gt hd⟩

#print axioms markedOccurrenceQuotientNonzero

end HodgeLean.Papers.G34
