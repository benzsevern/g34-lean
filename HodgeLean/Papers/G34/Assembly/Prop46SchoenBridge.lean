module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46Schoen
public import HodgeLean.Papers.G34.PairedRamificationParity
public import HodgeLean.Foundations.Program.G34Native.SupplierSchoenRoute

/-!
# The Schoen bridge: `MarkedSchoenInput` from the adaptation route's unit statements

Consumer-first bridge.

The G34 statements, as named propositions at the marked rows:
* G1 `MarkedSupplierCurveModels`, G2 `MarkedSupplierBranchEnumeration` with its two counts
  `MarkedSupplierHalfExponents` (every exponent is `m/2`) and `MarkedSupplierGenusCount`, G4
  `MarkedSupplierPairIndices`;
* the tower value `MarkedSupplierTowerValue` (G3 = L2 + L3 at G1, G2, G4), derived here as
  `markedSupplierTowerValue_of_units`, and its common choice `markedSchoenTowers`;
* G5 `MarkedComplementAbelRange` (an Abel square at the chosen tower, chosen together with its
  primitive ranges for every normalised coordinate system, `MarkedComplementNormalizedCoords`);
* G7 `MarkedComplementGeneratorTwist` (coordinates at the canonical generator become normalised
  after a Galois twist) and the generic G7 unit `CycAlgebraicTwistInvariant` (`cyc_Algebraic` does
  not change under the twist; stated in `SupplierSchoenRouteDefs`).

The generic units L2, L3, L4b (T14 application), L4c (generic 6a), L5a-b (U17 application), L5c
(generic 6b) and L6 (form bridge) are stated in
`HodgeLean.Foundations.Program.G34Native.SupplierSchoenRouteDefs`.

`markedSchoenInput_of_route` derives `MarkedSchoenInput` from all of them, through
`supplier_retained_primitive_algebraic_of_transfer` (F4) and `MarkedSchoenInput.of_full` (F5).
Implication from the listed unit statements; it is not evidence that they hold.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Papers
open scoped CategoryTheory.MonObj TensorProduct BigOperators

namespace HodgeLean.Foundations.Program.G34Native

open HodgeLean.Papers.G34 MarkedSupplierProjectors
open HodgeLean.Foundations.Program.SupplierSchoenRoute

set_option quotPrecheck false in
local notation "Q₀" => (fun (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount) =>
  (markedComplementQuotient s j).Q)
set_option quotPrecheck false in
local notation "row(" j ")" => (markedOrderedComplementEquiv j).1
set_option quotPrecheck false in
local notation "order(" j ")" => (OrderedSupplierRank.chart (row(j))).m

namespace Prop46

/-- The height `h` of the tower at a marked row: `h + 1 = rank = 2k`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1 (`dim P_χ`) and Lemma 4.4. -/
@[expose] public def markedTowerHeight (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount) : ℕ :=
  rank s (row(j)) - 1

/-- Towers at every marked row: a `SupplierCyclicChartTower` on the cover at `s` for the chart of
`row(j)`, of height `rank - 1`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1 and Lemma 4.4. -/
@[expose] public def MarkedSchoenTowers :=
  ∀ (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount),
    SupplierCyclicChartTower (markedPrintedGeometricPrymFamily.cover s)
      (OrderedSupplierRank.chart (row(j))) (markedTowerHeight s j)

/-- **G1.** Algebraic curve models `C₀, Y₀ = C/ker χ, Z₀ = C/H` at every retained cover and every
retained row. Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1 (lines 223-230);
`markedSupplierCurveModels`; G32 v1.0.1 `s0_supplier_model_maps`. -/
@[expose] public def MarkedSupplierCurveModels : Prop :=
  ∀ (s : PrintedCoverIndex) (b : support),
    Nonempty (SupplierChartCurveModels (markedPrintedGeometricPrymFamily.cover s)
      (OrderedSupplierRank.chart b))

/-- **G2 (branch enumeration).** Every system of curve models at a retained cover has ordered branch
points whose rotations carry the chart's exponents (this includes risk RA: the cover's branch data
matches the chart's exponent list). Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, Lemma 4.3
(`lem:classdatum`); `markedSupplierBranchEnumeration`, `markedSupplier_exponents_eq_chart`; G32
v1.0.1 `s0_branch_enumeration`. -/
@[expose] public def MarkedSupplierBranchEnumeration : Prop :=
  ∀ (s : PrintedCoverIndex) (b : support)
    (M : SupplierChartCurveModels (markedPrintedGeometricPrymFamily.cover s)
      (OrderedSupplierRank.chart b)),
    Nonempty (SupplierChartBranchEnumeration M)

/-- **G2 (all exponents `m/2`).** Every local monodromy is an involution, so every exponent of a
retained chart is `m/2`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, line 254. -/
@[expose] public def MarkedSupplierHalfExponents : Prop :=
  ∀ (b : support) (t : Fin (supplier_chart_exponents (OrderedSupplierRank.chart b)).length),
    2 * (supplier_chart_exponents (OrderedSupplierRank.chart b))[t] =
      (OrderedSupplierRank.chart b).m

/-- **G2 (genus count).** At every marked row, on every tower, `rank + 2 = 2 g(Z) + #branch
points` (Riemann-Hurwitz and the primitive dimension for `Y → Z`; hypothesis `hgenus` of G32's 6a
with `2 P.k = rank`).
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1 (`dim P_χ`, lines 228-230) and line 254; Schoen,
Compositio Math. 65 (1988), §1. -/
@[expose] public def MarkedSupplierGenusCount : Prop :=
  ∀ (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount)
    (R : SupplierCyclicChartTower (markedPrintedGeometricPrymFamily.cover s)
      (OrderedSupplierRank.chart (row(j))) (markedTowerHeight s j)),
    SupplierChartGenusCount R (rank s (row(j)) / 2)

/-- **G4 (pair indices).** The exponent list of every retained chart has a pairing with pair sums
`m`. Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, line 254 (`m/2 + m/2 = m`);
`markedSupplier_pairIndices`; G32 v1.0.1 `selectedPairIndices`. -/
@[expose] public def MarkedSupplierPairIndices : Prop :=
  ∀ b : support, Nonempty (SupplierChartPairing (OrderedSupplierRank.chart b))

/-- **Tower value.** Towers exist at every marked row. Source: G34 v1.5 (weil-qsqrt3-v1.5.tex),
Lemma 4.4; `markedSupplierTower`. -/
@[expose] public def MarkedSupplierTowerValue : Prop := Nonempty MarkedSchoenTowers

/-- The common choice of towers, shared by every unit stated at a tower.
Source: `MarkedSupplierTowerValue`. -/
@[expose] public def markedSchoenTowers (hT : MarkedSupplierTowerValue) : MarkedSchoenTowers :=
  Classical.choice hT

/-- **Normalised coordinates (G5's convention).** Cyclotomic coordinates on `H¹(Q₀ s j)` in which
every `u ∈ H` acts as the scalar `ζ^{χ(u)}` of `supplier_fieldValue`: `cyc_scalar e (ζ^{χ(u)})` is
the quotient deck action of `u`. In particular `ζ` acts as the deck action of every generator `u₀`
with `χ(u₀) = ofAdd 1` (sign `ε = +1`: `curveJacobianRepresentation u` is the pullback along
`u⁻¹`, matching the `R.a (u⁻¹)` of `SupplierMarkedPrimitiveRange.hDeck`). This replaces the
antecedent at `canonicalGenerator j`, whose character value is an unknown unit `a ∈ (ℤ/m)ˣ`
(`exists_primitive_value.choose`); G5 is stated for normalised coordinates and G7
(`MarkedComplementGeneratorTwist`, `CycAlgebraicTwistInvariant`) passes between the two.
Owner: G5 (statement), G7 (passage from the canonical generator).
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1 (`F_χ = ℚ(μ_m)` acts on `P_χ`, line 228) and §4.2,
Proposition 4.6, Step 2 (line 305). -/
@[expose] public def MarkedComplementNormalizedCoords (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount)
    (e : HQ (Q₀ s j).X 1 ≃ₗ[ℚ] (Fin (2 * (rank s (row(j)) / 2)) → cyc_Field (order(j)))) : Prop :=
  ∀ u : (OrderedSupplierRank.chart (row(j))).H,
    cyc_scalar e (SupplierDeterminant.supplier_fieldValue (OrderedSupplierRank.chart (row(j))) u) =
      markedComplementDeckAction s j u

/-- **G5 (Abel square and primitive range).** At the chosen tower of every marked row: an Abel
square of `C₀` into the Jacobian at `s` and of `Y` into its Jacobian, chosen together with its
primitive ranges: for every normalised coordinate system on `H¹(Q₀ s j)`
(`MarkedComplementNormalizedCoords`), a deck action on `H¹` of the Jacobian, compatible with the
tower's residual deck through this square, for which the range of the pullback along the selected
quotient is the `ker χ`-invariant part of the `Φ_m`-kernel and the deck acts by the coordinates'
cyclotomic scalars. The square is existential, not a separate choice: `SupplierMarkedAbelSquare`
does not ask `jC` to be deck-equivariant, so the primitive range cannot hold at an arbitrary square.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1 (`P_χ`, `F_χ`, line 228) and Lemma 4.3; Schoen,
Compositio Math. 65 (1988), Remark 1.4; `markedComplement_abel_map`,
`markedComplement_primitive_range`; inputs `markedComplementQuotient_h1`,
`markedComplementQuotient_numerator_eq`. -/
@[expose] public def MarkedComplementAbelRange : Prop :=
  ∀ (hT : MarkedSupplierTowerValue) (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount),
    ∃ Sq : SupplierMarkedAbelSquare (markedSchoenTowers hT s j) (MarkedOccurrenceData.jac s).X,
      ∀ e : HQ (Q₀ s j).X 1 ≃ₗ[ℚ] (Fin (2 * (rank s (row(j)) / 2)) → cyc_Field (order(j))),
        MarkedComplementNormalizedCoords s j e →
        Nonempty (SupplierMarkedPrimitiveRange (markedSchoenTowers hT s j) (Q₀ s j).X e
          (MarkedOccurrenceData.jac s).X Sq.jC (markedComplementQuotient s j).map.hom)

/-- **G7 (generator twist).** Coordinates in which `ζ` acts as the deck action of the canonical
generator become normalised after a Galois twist: if `χ(canonicalGenerator j) = a`, the twist by `σ`
with `σ(ζ^a) = ζ` works, given that the quotient deck action factors through `χ` multiplicatively.
The twisted coordinates are `e.trans (piCongrRight σ)`, the body of `cyc_twist σ e`
(`CyclotomicCoordinates.lean`). With `CycAlgebraicTwistInvariant` this removes the dependence on the
opaque choice in `canonicalGenerator`. Owner: G7 (with G5). Source: G34 v1.5 (weil-qsqrt3-v1.5.tex),
§4.1 (`χ` has order `m`, `F_χ = ℚ(μ_m)`, line 228) and §4.2, Proposition 4.6, Step 2 (line 305). -/
@[expose] public def MarkedComplementGeneratorTwist : Prop :=
  ∀ (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount)
    (e : HQ (Q₀ s j).X 1 ≃ₗ[ℚ] (Fin (2 * (rank s (row(j)) / 2)) → cyc_Field (order(j)))),
    cyc_scalar e (IsCyclotomicExtension.zeta (order(j)) ℚ (cyc_Field (order(j)))) =
      markedComplementDeckAction s j (canonicalGenerator j) →
    ∃ σ : cyc_Field (order(j)) ≃ₐ[ℚ] cyc_Field (order(j)),
      MarkedComplementNormalizedCoords s j
        (e.trans (LinearEquiv.piCongrRight fun _ => σ.toLinearEquiv))

/-- **G3.** The tower value from the curve models (G1), the branch enumeration (G2), the pair
indices (G4), the prefix (L2) and the paired blow-ups (L3). Source: G32 v1.0.1
`jointSelectedPrefix_exists` and `jointSelectedOrientedPositiveData`. -/
public theorem markedSupplierTowerValue_of_units (hG1 : MarkedSupplierCurveModels)
    (hG2 : MarkedSupplierBranchEnumeration) (hG4 : MarkedSupplierPairIndices)
    (hL2 : SupplierChartPrefixOfModels) (hL3 : SupplierChartNormalizationOfPrefix) :
    MarkedSupplierTowerValue := by
  refine ⟨fun s j => ?_⟩
  let M := Classical.choice (hG1 s (row(j)))
  let E := Classical.choice (hG2 s (row(j)) M)
  let P := Classical.choice (hG4 (row(j)))
  let Pre := Classical.choice (hL2 M (markedTowerHeight s j))
  exact SupplierCyclicChartTower.ofParts M E P Pre (Classical.choice (hL3 E P Pre))

/-- At a marked row, `k = rank / 2` is positive and `h + 1 = 2k` for the tower height.
Source: `row_rank_pos`, `marked_retained_rank_mod_two`. -/
public theorem markedTowerHeight_degree (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount) :
    0 < rank s (row(j)) / 2 ∧ markedTowerHeight s j + 1 = 2 * (rank s (row(j)) / 2) := by
  have hpos := row_rank_pos s j
  have hpar := marked_retained_rank_mod_two s (row(j))
  unfold markedTowerHeight
  omega

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **Schoen bridge.** `MarkedSchoenInput` from the adaptation route's unit statements: the G34
units G1, G2 (enumeration, `m/2` exponents, genus count), G4, G5 (Abel square with primitive
ranges, at normalised coordinates), G7 (generator twist, twist invariance) and the generic
units L2, L3, L4b, L4c, L5a-b, L5c, L6, at the common choice of towers. Each factor gets
`cyc_Algebraic` at the twisted coordinates from `supplier_retained_primitive_algebraic_of_transfer`
(F4), hence at the given ones (`CycAlgebraicTwistInvariant`), and `MarkedSchoenInput.of_full` (F5)
concludes.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), Lemma 4.4 (`lem:schoen`, lines 248-252) and
`lem:schoenR` (lines 256-264); Schoen, Compositio Math. 65 (1988), Theorem 2.0 and Corollary 3.1. -/
public theorem markedSchoenInput_of_route
    (hG1 : MarkedSupplierCurveModels) (hG2 : MarkedSupplierBranchEnumeration)
    (hG2half : MarkedSupplierHalfExponents) (hG2genus : MarkedSupplierGenusCount)
    (hG4 : MarkedSupplierPairIndices)
    (hL2 : SupplierChartPrefixOfModels) (hL3 : SupplierChartNormalizationOfPrefix)
    (hG5 : MarkedComplementAbelRange) (hG7 : MarkedComplementGeneratorTwist)
    (hG7inv : CycAlgebraicTwistInvariant)
    (hL4b : SupplierChartPositiveExportsOfTower) (hL4c : SupplierChartTowerCurveCycles)
    (hL5ab : SupplierChartZeroExportsOfTower) (hL5c : SupplierChartZeroCurveCycles)
    (hL6 : SupplierHTransferOfInvariantPrimitive) :
    MarkedSchoenInput := by
  have hT := markedSupplierTowerValue_of_units hG1 hG2 hG4 hL2 hL3
  refine MarkedSchoenInput.of_full fun s j e he => ?_
  obtain ⟨hk, hdeg⟩ := markedTowerHeight_degree s j
  obtain ⟨σ, hσ⟩ := hG7 s j e he
  obtain ⟨Sq, hSq⟩ := hG5 hT s j
  obtain ⟨Pr⟩ := hSq _ hσ
  have hexp : SupplierChartExponentBounds (OrderedSupplierRank.chart (row(j))) := by
    intro t
    have h2 := hG2half (row(j)) t
    have h3 := (OrderedSupplierRank.chart (row(j))).three_le
    omega
  refine (hG7inv (cupProductOf (Q₀ s j).X) σ e).mp ?_
  exact supplier_cyc_algebraic_of_units hL4b hL4c hL5ab hL5c hL6 (markedSchoenTowers hT s j)
    (rank s (row(j)) / 2) hk hdeg (Q₀ s j).X
    (e.trans (LinearEquiv.piCongrRight fun _ => σ.toLinearEquiv)) (MarkedOccurrenceData.jac s).X
    (markedComplementQuotient s j).map.hom (markedComplementQuotient_h1 s j).1
    Sq Pr hexp (hG2genus s j (markedSchoenTowers hT s j))

#print axioms markedSupplierTowerValue_of_units
#print axioms markedTowerHeight_degree
#print axioms markedSchoenInput_of_route

end Prop46

end HodgeLean.Foundations.Program.G34Native
