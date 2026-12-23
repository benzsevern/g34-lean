module

public import HodgeLean.Papers.G34.MarkedOccurrenceQuotientWiringDefs
import HodgeLean.Papers.G34.MarkedPrimitiveImageCount
import HodgeLean.Foundations.Program.G34Native.MarkedSupplierProjectorsChecks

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

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Evaluate the dimension formula at a retained signed copy of the printed base,
using the same complement and quotient throughout.
Source: G34 v1.5 §4.2, Proposition 4.6 (checked against source). -/
public theorem printedBaseOccurrenceQuotientApplication :
    ∃ (r : ℕ) (e : Fin r ≃ Copies) (N : ∀ s, Copies → AbelianQuotient.Subvariety (J s))
      (j : Fin r),
      let b := (e j).1
      let q := (ordered_complement_quotients_of_subvarieties J (fun s k => N s (e k))).choose
        printedCoverBase j
      ccm2_IsogenyOnPoints (AbelianQuotient.additionMap (S printedCoverBase b)
        (N printedCoverBase (e j))) ∧
      Function.Surjective (Point.map q.map.hom) ∧
      {x : ComplexPoint (J printedCoverBase).X | Point.map q.map.hom x = 1} =
        Set.range (Point.map (N printedCoverBase (e j)).inclusion.hom) ∧
      2 * TopologicalSpace.dim q.Q.X.left =
        (OrderedSupplierRank.chart b).m.totient * rank printedCoverBase b ∧
      TopologicalSpace.dim q.Q.X.left ≠ 0 ∧ 0 < rank printedCoverBase b := by
  obtain ⟨r, e, N, hadd⟩ := signedCopies_ordered_complements support expansion.weight J S
  obtain ⟨row, hrow⟩ := marked_retained_support_nonempty
  let retained : support := ⟨row, hrow⟩
  have hweight : expansion.weight retained.val ≠ 0 := ((Finset.mem_filter.mp hrow).2).1
  let k : Copies := ⟨retained, ⟨0, Int.natAbs_pos.mpr hweight⟩⟩
  let j := e.symm k
  have hb : (e j).1 = retained := congrArg (fun c : Copies => c.1) (e.apply_symm_apply k)
  have hr : 0 < rank printedCoverBase (e j).1 := by
    rw [hb]
    exact ((Finset.mem_filter.mp hrow).2).2.2
  have hm : 3 ≤ orderOf (expansion.character (e j).1) := by
    rw [hb]
    exact ((Finset.mem_filter.mp hrow).2).2.1
  have hpos : 0 < ((OrderedSupplierRank.chart (e j).1).m).totient * rank printedCoverBase (e j).1 :=
    Nat.mul_pos (Nat.totient_pos.mpr (lt_of_lt_of_le (by decide : 0 < 3) hm)) hr
  let b := (e j).1
  let quotients := ordered_complement_quotients_of_subvarieties J (fun t k => N t (e k))
  letI := (torusCohomology_cupProductOf (S printedCoverBase b).B.X).finite
  letI : NeZero (OrderedSupplierRank.chart b).m := inferInstance
  have hd := complement_quotient_dim_of_cyclotomic_coords
    (quotients.choose printedCoverBase j) (hadd printedCoverBase (e j))
    (quotients.choose_spec.1 printedCoverBase j) (quotients.choose_spec.2.1 printedCoverBase j)
    (OrderedSupplierRank.chart b).m (rank printedCoverBase b)
    (cyclotomicCoordinatesOfCount (OrderedSupplierRank.chart b).m
      (rank printedCoverBase b) (marked_hcount printedCoverBase b))
  exact ⟨r, e, N, j, hadd printedCoverBase (e j), quotients.choose_spec.1 printedCoverBase j,
    quotients.choose_spec.2.1 printedCoverBase j, hd, fun hz => by
      rw [hz, Nat.mul_zero] at hd
      exact (Nat.ne_of_gt hpos) hd.symm, hr⟩

public theorem markedOccurrenceQuotientNonzero_aux :
    ∃ (r : ℕ) (e : Fin r ≃ Copies) (N : ∀ s, Copies → AbelianQuotient.Subvariety (J s))
      (j : Fin r),
      let q := (ordered_complement_quotients_of_subvarieties J (fun s k => N s (e k))).choose
      0 < TopologicalSpace.dim (q printedCoverBase j).Q.X.left ∧
      0 < rank printedCoverBase (e j).1 := by
  obtain ⟨r, e, N, j, _, _, _, _, hdim, hrank⟩ := printedBaseOccurrenceQuotientApplication
  exact ⟨r, e, N, j, Nat.pos_of_ne_zero hdim, hrank⟩

#print axioms printedBaseOccurrenceQuotientApplication
#print axioms markedOccurrenceQuotientNonzero_aux

local notation "complements" => signedCopies_ordered_complements support expansion.weight J S

local notation "orderedKernels" => (fun s j =>
  markedOrderedComplements s (markedOrderedComplementEquiv j))
local notation "markedQuotientChoices" => ordered_complement_quotients_of_subvarieties J orderedKernels

/-- Addition of the marked numerator image and its selected complement is an isogeny.
Source: G34 v1.5, §4.2, Proposition 4.6 (checked against source). -/
public theorem markedOrderedComplements_addition_isogeny_aux
    (s : PrintedCoverIndex) (k : Copies) :
    ccm2_IsogenyOnPoints (AbelianQuotient.additionMap (S s k.1) (markedOrderedComplements s k)) :=
  (AbelianQuotient.projector_image_retraction_addition (MarkedOccurrenceData.numerator s k.1)
    (Nat.card (expansion.subgroup k.1.val)) Nat.card_pos
    (GaloisCurveCover.cyclotomicNumerator_sq _ _ _)).2

/-- The surjectivity input for the quotient dimension formula on every marked fibre and copy.
Source: G34 v1.5, §4.2, Proposition 4.6 (checked against source). -/
public theorem marked_p2a2_complement_quotient_surjective_actual_aux
    (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount) :
    Function.Surjective (Point.map (markedComplementQuotient s j).map.hom) :=
  (markedQuotientChoices).choose_spec.1 s j

/-- The kernel input for the quotient dimension formula on every marked fibre and copy.
Source: G34 v1.5, §4.2, Proposition 4.6 (checked against source). -/
public theorem marked_p2a3_complement_quotient_kernel_actual_aux
    (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount) :
    {x : ComplexPoint (J s).X | Point.map (markedComplementQuotient s j).map.hom x = 1} =
      Set.range (Point.map (orderedKernels s j).inclusion.hom) :=
  (markedQuotientChoices).choose_spec.2.1 s j

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The quotient dimension of each retained signed copy on the actual marked family.
Source: G34 v1.5, Proposition 4.6, Spaces, classes and degrees (checked against source). -/
public theorem markedComplementQuotient_dim_aux (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount) :
    2 * TopologicalSpace.dim (markedComplementQuotient s j).Q.X.left =
      (OrderedSupplierRank.chart (markedOrderedComplementEquiv j).1).m.totient *
        rank s (markedOrderedComplementEquiv j).1 := by
  let b := (markedOrderedComplementEquiv j).1
  letI := (torusCohomology_cupProductOf (S s b).B.X).finite
  letI : NeZero (OrderedSupplierRank.chart b).m := inferInstance
  exact complement_quotient_dim_of_cyclotomic_coords
    (markedComplementQuotient s j)
    (markedOrderedComplements_addition_isogeny_aux s (markedOrderedComplementEquiv j))
    (marked_p2a2_complement_quotient_surjective_actual_aux s j)
    (marked_p2a3_complement_quotient_kernel_actual_aux s j)
    (OrderedSupplierRank.chart b).m (rank s b)
    (cyclotomicCoordinatesOfCount (OrderedSupplierRank.chart b).m
      (rank s b) (marked_hcount s b))

/-- The doubled sum of quotient dimensions counts all signed copies.
Source: G34 v1.5, Proposition 4.6, Spaces, classes and degrees (checked against source). -/
public theorem markedComplementQuotient_total_dim_aux (s : PrintedCoverIndex) :
    2 * ∑ j : Fin markedOrderedComplementCount,
      TopologicalSpace.dim (markedComplementQuotient s j).Q.X.left =
    ∑ j : Fin markedOrderedComplementCount,
      (OrderedSupplierRank.chart (markedOrderedComplementEquiv j).1).m.totient *
        rank s (markedOrderedComplementEquiv j).1 := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => markedComplementQuotient_dim_aux s j)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The selected family contains a positive-dimensional quotient at the printed base.
Source: G34 v1.5, §4.2, Proposition 4.6 (checked against source). -/
public theorem markedComplementQuotient_positive_actual_aux :
    ∃ j : Fin markedOrderedComplementCount,
      0 < TopologicalSpace.dim (markedComplementQuotient printedCoverBase j).Q.X.left := by
  obtain ⟨row, hrow⟩ := marked_retained_support_nonempty
  let retained : support := ⟨row, hrow⟩
  have hweight : expansion.weight retained.val ≠ 0 := ((Finset.mem_filter.mp hrow).2).1
  let k : Copies := ⟨retained, ⟨0, Int.natAbs_pos.mpr hweight⟩⟩
  let j := markedOrderedComplementEquiv.symm k
  have hb : (markedOrderedComplementEquiv j).1 = retained :=
    congrArg (fun c : Copies => c.1) (markedOrderedComplementEquiv.apply_symm_apply k)
  have hr : 0 < rank printedCoverBase (markedOrderedComplementEquiv j).1 := by
    rw [hb]
    exact ((Finset.mem_filter.mp hrow).2).2.2
  have hm := (OrderedSupplierRank.chart (markedOrderedComplementEquiv j).1).three_le
  have hpos := Nat.mul_pos (Nat.totient_pos.mpr (lt_of_lt_of_le (by decide : 0 < 3) hm)) hr
  rw [← markedComplementQuotient_dim_aux printedCoverBase j] at hpos
  refine ⟨j, Nat.pos_of_ne_zero ?_⟩
  intro hz
  rw [hz, Nat.mul_zero] at hpos
  exact Nat.lt_irrefl 0 hpos

end HodgeLean.Papers.G34
