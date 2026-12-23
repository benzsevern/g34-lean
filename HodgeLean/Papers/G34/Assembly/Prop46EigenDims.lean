module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46FrameBasis
public import HodgeLean.Foundations.Library.LinearAlgebra.CyclotomicEigenspace
public import HodgeLean.Foundations.Library.Representation.PrimitiveCyclicAnnihilation

/-!
# The eigenspace dimensions of the canonical quotient deck action

Supplies the named input `Prop46.CanonicalEigenspaceDimensions` of the canonical frame in two
steps.

1. **Cyclotomic annihilation** (`markedComplementDeckAction_cyclotomic`): the quotient deck
   action `T` of the canonical generator satisfies `Φ_m(T) = 0` on rational `H¹` of the
   selected quotient. The quotient pullback is injective with range the restriction kernel of
   the canonical complement, on which the cyclotomic numerator acts by `|H|`
   (`markedComplementQuotient_numerator_eq`); the numerator pulls back to
   `∑_h coeff(h) ρ(h⁻¹)`, which `Φ_m(ρ(g))` annihilates
   (`PrimitiveCyclicAnnihilation.aeval_cyclotomic_apply_eq_zero`); descend through
   `markedComplementDeckAction_spec`.
2. **Equal dimensions** (`CyclotomicEigenspace.totient_mul_finrank_eigenspace_baseChange`):
   `φ(m) · dim V_t = dim_ℚ H¹(Q) = 2 dim Q = φ(m) · rank`, so `dim V_t = rank s (row j)`.

Claimed: the named input on every fibre, copy and unit, and the canonical frame with no input
left.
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
local notation "row(" j ")" => (markedOrderedComplementEquiv j).1
set_option quotPrecheck false in
local notation "order(" j ")" => (OrderedSupplierRank.chart (row(j))).m

namespace Prop46

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- On every quotient class the cyclotomic numerator of the copy's term acts by `|H|`.
Source: G34 v1.5, §4.2, Proposition 4.6, Step 2 (`H¹(Y′)` is the kernel of restriction to the
complement `[|H′|] − N₀e′`), TeX lines 304-305 of weil-qsqrt3-v1.5.tex
(checked against source); `markedComplementQuotient_h1`,
`AbelianQuotient.ker_imageSubvariety_inclusion_pullback`,
`AbelianQuotient.projectorDifference_pullback`. -/
public theorem markedComplementQuotient_numerator_eq (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount) (w : HQ (Q₀ s j).X 1) :
    homPullback (MarkedOccurrenceData.numerator s (row(j))).hom 1
        (homPullback (markedComplementQuotient s j).map.hom 1 w) =
      (Nat.card (expansion.subgroup (row(j)).val) : ℚ) •
        homPullback (markedComplementQuotient s j).map.hom 1 w := by
  have hw : homPullback (markedComplementQuotient s j).map.hom 1 w ∈
      LinearMap.ker (homPullback
        (markedOrderedComplements s (markedOrderedComplementEquiv j)).inclusion.hom 1) := by
    rw [← (markedComplementQuotient_h1 s j).2]
    exact ⟨w, rfl⟩
  rw [markedOrderedComplements_eq, AbelianQuotient.ker_imageSubvariety_inclusion_pullback,
    LinearMap.mem_ker, AbelianQuotient.projectorDifference_pullback, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hw
  exact hw.symm

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **Step 1.** The quotient deck action of the canonical generator is annihilated by the
cyclotomic polynomial of the chart order on rational `H¹` of the selected quotient.
Source: G34 v1.5, §4.1 (`F_χ = ℚ(ζ_m)` acts on the primitive part) and §4.2, Proposition 4.6,
Step 2, TeX lines 228-234 and 304-305 of weil-qsqrt3-v1.5.tex
(checked against source); `markedComplementQuotient_numerator_eq`,
`CyclotomicNumeratorDeck.numerator_pullback`,
`PrimitiveCyclicAnnihilation.aeval_cyclotomic_apply_eq_zero`,
`CyclotomicEigenspace.aeval_eq_zero_of_intertwine`. -/
public theorem markedComplementDeckAction_cyclotomic (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount) :
    Polynomial.aeval (markedComplementDeckAction s j (canonicalGenerator j))
      (Polynomial.cyclotomic (order(j)) ℚ) = 0 := by
  refine CyclotomicEigenspace.aeval_eq_zero_of_intertwine _ (markedComplementQuotient_h1 s j).1
    _ _ (markedComplementDeckAction_spec s j (canonicalGenerator j)) _ fun w => ?_
  rw [curveJacobian_algebraicDeck_pullback]
  have hn : homPullback (MarkedOccurrenceData.numerator s (row(j))).hom 1 =
      ∑ h, (MarkedSupplierProjectors.cyclotomicCoefficient (expansion.subgroup (row(j)).val)
          (expansion.character (row(j)).val) h : ℚ) •
        curveJacobianRepresentation (markedPrintedGeometricPrymFamily.cover s).C
          (markedPrintedGeometricPrymFamily.cover s).holomorphic_action h⁻¹ :=
    CyclotomicNumeratorDeck.numerator_pullback _ _ _
  have hx := markedComplementQuotient_numerator_eq s j w
  rw [hn] at hx
  exact PrimitiveCyclicAnnihilation.aeval_cyclotomic_apply_eq_zero
    (curveJacobianRepresentation (markedPrintedGeometricPrymFamily.cover s).C
      (markedPrintedGeometricPrymFamily.cover s).holomorphic_action)
    (expansion.subgroup (row(j)).val) (expansion.character (row(j)).val) (canonicalGenerator j)
    (canonicalGenerator_primitive j) Nat.card_pos.ne' hx

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **The named input holds.** Every eigenspace of the complexified canonical action at a primitive
power `root^t` has dimension `rank s (row j)`: `φ(m)` times it is
`dim_ℚ H¹(Q) = 2 dim Q = φ(m) · rank`. Source: G34 v1.5, §4.1 ("all `V_t` have the same dimension
`h`") and §4.2, Proposition 4.6 (`dim P_i = φ(m_i) h_i / 2`), TeX lines 228-234 and 288 of
weil-qsqrt3-v1.5.tex (checked against source); `markedComplementDeckAction_cyclotomic`,
`CyclotomicEigenspace.totient_mul_finrank_eigenspace_baseChange`, `markedComplementQuotient_dim`,
`TorusCohomology.finrank_eq`. -/
public theorem canonicalEigenspaceDimensions_supplied : CanonicalEigenspaceDimensions := by
  intro s j t
  have h3 : 3 ≤ order(j) := (OrderedSupplierRank.chart (row(j))).three_le
  have hφ : 0 < (order(j)).totient := Nat.totient_pos.mpr (by omega)
  have h := CyclotomicEigenspace.totient_mul_finrank_eigenspace_baseChange
    (markedComplementDeckAction s j (canonicalGenerator j)) (by omega : 0 < order(j))
    (markedComplementDeckAction_cyclotomic s j) (canonicalGenerator_primitive j)
    (ZMod.val_coe_unit_coprime t)
  rw [(torusCohomology_cupProductOf (markedComplementQuotient s j).Q.X).finrank_eq,
    markedComplementQuotient_dim s j] at h
  exact Nat.eq_of_mul_eq_mul_left hφ h

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The canonical signed frame with no named input left: `canonicalFrame` at the supplied
eigenspace dimensions.
Source: G34 v1.5, §4.2, Proposition 4.6, Spaces, classes and degrees and Step 2, TeX lines
288 and 304-305 of weil-qsqrt3-v1.5.tex (checked against source);
`canonicalEigenspaceDimensions_supplied`. -/
@[expose] public def canonicalSignedFrame : SignedFrame :=
  canonicalFrame canonicalEigenspaceDimensions_supplied

#print axioms markedComplementQuotient_numerator_eq
#print axioms markedComplementDeckAction_cyclotomic
#print axioms canonicalEigenspaceDimensions_supplied
#print axioms canonicalSignedFrame

end Prop46

end HodgeLean.Foundations.Program.G34Native
