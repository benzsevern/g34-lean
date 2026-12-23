module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46EigenDims
public import HodgeLean.Papers.G34.Assembly.Prop46Degree
public import HodgeLean.Foundations.Program.CyclotomicWeilDefs

/-!
# The marked Schoen input and the Step 3 units of Proposition 4.6 (definitions)

Definitions for the Schoen input.

* `MarkedSchoenInput`: Lemma 4.4 at the selected quotients, in the narrow form Proposition 4.6
  consumes (one nonzero rational Weil wedge with an algebraic cup class, for every cyclotomic
  coordinate system compatible with the deck action). The theorem
  `markedSchoenInput_holds` (`Prop46SchoenFinal`) shows that it holds.
* `MarkedSchoenFactors`: the consumer-side package (coordinates, wedges, algebraicity).
* The pairing statements as named propositions: `SchoenKunnethPairing`, `SchoenFactorTailPairing`
  and `SchoenSignedComponent` (the condition `c_{j,t_j} ≠ 0`), and the coordinates as
  `MarkedComplementCoords`. They are statements here, not theorems.

Definitions only.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Papers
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

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Lemma 4.4 at the selected quotients, in the form Proposition 4.6 uses: on each selected
quotient, for every cyclotomic coordinate system whose primitive root acts as the quotient deck
action of the canonical generator, some nonzero rational Weil wedge has an algebraic cup class.
Source: weil-qsqrt3-v1.5.tex Lemma 4.4 (lem:schoen, lines 244-256), as used in Prop 4.6 /
Cor 4.7; C. Schoen, Compositio Math. 65 (1988), Thm 2.0, Cor 3.1, via the paper's lem:schoenR
(line 258). The Weil class inputs of Proposition 4.6 reduce to it together with
`MarkedComplementCoords`. -/
public structure MarkedSchoenInput : Prop where
  supply : ∀ (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount)
    (e : HQ (Q₀ s j).X 1 ≃ₗ[ℚ] (Fin (2 * (rank s (row(j)) / 2)) → cyc_Field (order(j)))),
    cyc_scalar e (IsCyclotomicExtension.zeta (order(j)) ℚ (cyc_Field (order(j)))) =
      markedComplementDeckAction s j (canonicalGenerator j) →
    ∃ w ∈ cyc_wedges e, w ≠ 0 ∧
      (cupProductOf (Q₀ s j).X).cupWedgeMap _ w ∈
        algebraicCycleClassSpan (Q₀ s j).X (rank s (row(j)) / 2)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **F0 (named input).** Deck-compatible cyclotomic coordinates exist on each selected
quotient: `H¹(Q₀ s j, ℚ)` is a free `ℚ(ζ_m)`-module of rank `2 * (rank / 2)` on which `ζ_m` acts as
the deck action of the canonical generator. Unit F0 (= Y-1a). It is supplied by
`markedComplementCoords_supplied` (`Prop46SchoenCoords`), through the generic constructor
`cyc_exists_coords_of_cyclotomic` (`Foundations/Program/CyclotomicCoordinates`, built on
`g32y_cyclotomic_action` and `g32y_cyclotomic_coordinates`).
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1 (`F_χ = ℚ(μ_m)` acts on `P_χ`, line 228) and §4.2,
Proposition 4.6, Spaces, classes and degrees; `markedComplementDeckAction_cyclotomic`,
`markedComplementQuotient_dim`. -/
@[expose] public def MarkedComplementCoords : Prop :=
  ∀ (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount),
    ∃ e : HQ (Q₀ s j).X 1 ≃ₗ[ℚ] (Fin (2 * (rank s (row(j)) / 2)) → cyc_Field (order(j))),
      cyc_scalar e (IsCyclotomicExtension.zeta (order(j)) ℚ (cyc_Field (order(j)))) =
        markedComplementDeckAction s j (canonicalGenerator j)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Rational Schoen wedges on the selected quotients, with deck-compatible coordinates.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6, Spaces, classes and degrees
and Step 3; Lemma 4.4 (`lem:schoen`, lines 248-252). -/
public structure MarkedSchoenFactors where
  coords : ∀ s j,
    HQ (Q₀ s j).X 1 ≃ₗ[ℚ] (Fin (2 * (rank s (row(j)) / 2)) → cyc_Field (order(j)))
  coords_spec : ∀ s j, cyc_scalar (coords s j)
      (IsCyclotomicExtension.zeta (order(j)) ℚ (cyc_Field (order(j)))) =
    markedComplementDeckAction s j (canonicalGenerator j)
  wedge : ∀ s j, ⋀[ℚ]^(2 * (rank s (row(j)) / 2)) (HQ (Q₀ s j).X 1)
  wedge_mem : ∀ s j, wedge s j ∈ cyc_wedges (coords s j)
  wedge_ne : ∀ s j, wedge s j ≠ 0
  algebraic : ∀ s j, (cupProductOf (Q₀ s j).X).cupWedgeMap _ (wedge s j) ∈
    algebraicCycleClassSpan (Q₀ s j).X (rank s (row(j)) / 2)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Realize complex wedges of degree-one classes on a selected quotient as complex cohomology
classes: the base change of the cup wedge map, as in `g32p_wedgeClasses`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, the identity
`W_F(P) ⊗ ℂ = ⊕_t det V_t` (line 230); `g32p_wedgeClasses`. -/
@[expose] public def schoenRealize (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount) (n : ℕ) :
    ⋀[ℂ]^n (ℂ ⊗[ℚ] HQ (Q₀ s j).X 1) →ₗ[ℂ] ℂ ⊗[ℚ] HQ (Q₀ s j).X n :=
  letI := (torusCohomology_cupProductOf (Q₀ s j).X).finite
  ((cupProductOf (Q₀ s j).X).cupWedgeMap n).baseChange ℂ ∘ₗ
    (HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv n).symm.toLinearMap

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The per-factor tail `Z_j`: the class of the wedge of the frame vectors of factor `j`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6, Step 3 (the wedge of a basis
of `⊕_{t ≠ t_j} V_t`, lines 307-309). -/
@[expose] public def schoenFactorTail (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount)
    (vectors : ∀ j, Fin (m₀ s j) → ℂ ⊗[ℚ] HQ (Q₀ s j).X 1) :
    ℂ ⊗[ℚ] HQ (Q₀ s j).X (m₀ s j) :=
  schoenRealize s j (m₀ s j) (exteriorPower.ιMulti ℂ (m₀ s j) (vectors j))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The per-factor top cup with the factor tail `Z_j` of the canonical frame, as a linear map on
complex classes of the Schoen degree.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6, Step 3 (lines 307-309). -/
@[expose] public def schoenFactorPairing (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount)
    (hv : m₀ s j + 2 * (rank s (row(j)) / 2) = 2 * TopologicalSpace.dim (Q₀ s j).X.left) :
    ℂ ⊗[ℚ] HQ (Q₀ s j).X (2 * (rank s (row(j)) / 2)) →ₗ[ℂ]
      ℂ ⊗[ℚ] HQ (Q₀ s j).X (2 * TopologicalSpace.dim (Q₀ s j).X.left) :=
  (cupProductOf (Q₀ s j).X).cupC hv (schoenFactorTail s j (canonicalSignedFrame.vectors s))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The determinant line `det V_t` of the canonical frame's eigenspace at `root j ^ t`, in the
Schoen degree `2 * (rank / 2)`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, `det V_t` (line 230). -/
@[expose] public def schoenDetLine (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount) (t : (ZMod (order(j)))ˣ) :
    Submodule ℂ (⋀[ℂ]^(2 * (rank s (row(j)) / 2)) (ℂ ⊗[ℚ] HQ (Q₀ s j).X 1)) :=
  LinearMap.range (exteriorPower.map (2 * (rank s (row(j)) / 2))
    ((canonicalSignedFrame.action s j).eigenspace
      (canonicalSignedFrame.root j ^ t.val.val)).subtype)

/-- The signed unit `t_j` excluded from the canonical frame of factor `j`: `t_j = -sign (weight j)`,
the sign of the `j`-th coefficient of `-e_σ`, the character of the head line `W.Vs = det M_σ̄`
(TeX lines 288 and 318).
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6, Spaces, classes and degrees
(the signed embedding). -/
@[expose] public def schoenSignedUnit (j : Fin markedOrderedComplementCount) :
    (ZMod (order(j)))ˣ :=
  if 0 ≤ expansion.weight (row(j)).val then -1 else 1

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **P-1 (Künneth, consequence form).** On the ordered complement, if every per-factor top cup
of the factor tail with a rational factor is nonzero, then the top cup of the framed tail with
the rational external product is nonzero.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6, Step 3 (lines 307-309);
unit P-1. -/
@[expose] public def SchoenKunnethPairing : Prop :=
  ∀ (s : PrintedCoverIndex) (vectors : ∀ j, Fin (m₀ s j) → ℂ ⊗[ℚ] HQ (Q₀ s j).X 1)
    (factor : ∀ j, HQ (Q₀ s j).X (rank s (row(j))))
    (degree : (∑ j, rank s (row(j))) = 2 * (complementDimension s - tailHalfDegree s)),
    (∀ j, ∃ hv : m₀ s j + rank s (row(j)) = 2 * TopologicalSpace.dim (Q₀ s j).X.left,
      (cupProductOf (Q₀ s j).X).cupC hv (schoenFactorTail s j vectors)
        ((1 : ℂ) ⊗ₜ[ℚ] factor j) ≠ 0) →
    ∀ hv : 2 * tailHalfDegree s + 2 * (complementDimension s - tailHalfDegree s) =
        2 * complementDimension s,
      (cupProductOf (complementProduct s).X).cupC hv (framedTail s vectors)
        ((1 : ℂ) ⊗ₜ[ℚ] HQ.castEquiv (complementProduct s).X degree
          (rationalExternal (Q₀ s) (fun j => rank s (row(j))) factor)) ≠ 0

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **P-2 (one factor).** For the canonical frame, the top cup of the factor tail `Z_j` vanishes
on `det V_t` for `t ≠ t_j` and is nonzero on every nonzero element of `det V_{t_j}`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6, Step 3 (lines 307-309);
unit P-2. -/
@[expose] public def SchoenFactorTailPairing : Prop :=
  ∀ (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount)
    (hv : m₀ s j + 2 * (rank s (row(j)) / 2) = 2 * TopologicalSpace.dim (Q₀ s j).X.left),
    (∀ t, t ≠ schoenSignedUnit j → ∀ v ∈ schoenDetLine s j t,
      schoenFactorPairing s j hv (schoenRealize s j _ v) = 0) ∧
    (∀ v ∈ schoenDetLine s j (schoenSignedUnit j), v ≠ 0 →
      schoenFactorPairing s j hv (schoenRealize s j _ v) ≠ 0)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **P-3 content (`c_{j,t_j} ≠ 0`).** For deck-compatible coordinates, every nonzero rational
Weil wedge decomposes along the determinant lines of the canonical frame with a nonzero
component on the signed line.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6, Step 3 (lines 307-309: the
component of a nonzero rational class under every embedding is nonzero); unit P-3. -/
@[expose] public def SchoenSignedComponent : Prop :=
  ∀ (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount)
    (e : HQ (Q₀ s j).X 1 ≃ₗ[ℚ] (Fin (2 * (rank s (row(j)) / 2)) → cyc_Field (order(j)))),
    cyc_scalar e (IsCyclotomicExtension.zeta (order(j)) ℚ (cyc_Field (order(j)))) =
      markedComplementDeckAction s j (canonicalGenerator j) →
    ∀ w ∈ cyc_wedges e, w ≠ 0 →
      ∃ c : (ZMod (order(j)))ˣ →
          ⋀[ℂ]^(2 * (rank s (row(j)) / 2)) (ℂ ⊗[ℚ] HQ (Q₀ s j).X 1),
        (∀ t, c t ∈ schoenDetLine s j t) ∧
        HodgeBlocks.complexifyWedge _ w = ∑ t, c t ∧ c (schoenSignedUnit j) ≠ 0

example (j : Fin markedOrderedComplementCount) :
    schoenSignedUnit j = if 0 ≤ expansion.weight (row(j)).val then -1 else 1 := rfl

example (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount)
    (vectors : ∀ j, Fin (m₀ s j) → ℂ ⊗[ℚ] HQ (Q₀ s j).X 1) :
    schoenFactorTail s j vectors =
      schoenRealize s j (m₀ s j) (exteriorPower.ιMulti ℂ (m₀ s j) (vectors j)) := rfl

#print axioms MarkedSchoenInput
#print axioms MarkedSchoenFactors
#print axioms MarkedComplementCoords
#print axioms schoenRealize
#print axioms SchoenKunnethPairing
#print axioms SchoenFactorTailPairing
#print axioms SchoenSignedComponent

end Prop46

end HodgeLean.Foundations.Program.G34Native
