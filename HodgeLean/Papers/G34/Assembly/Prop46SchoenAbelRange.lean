module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46SchoenBridge
public import HodgeLean.Papers.G34.Assembly.Prop46EigenDims
public import HodgeLean.Foundations.Program.G34Native.SupplierSchoenRouteAbelSquare
public import HodgeLean.Foundations.Library.Representation.PrimitiveCyclicNumeratorFixed

/-!
# The G5 holder of the Schoen bridge: Abel square with primitive ranges

Step G5.4.

At every tower over the cover at `s` for the chart of a marked row (in particular at the bridge's
choice `Prop46.markedSchoenTowers hT s j`), the Abel square of G5.1 and the deck fields of G5.2
(`supplierMarkedAbelSquare_deck_curveJacobian`) carry, for every normalised coordinate system,
the two remaining fields of `SupplierMarkedPrimitiveRange` for the inverse-deck representation
`ρ = curveJacobianRepresentation` of the cover:

* `hScalar` (`markedComplementAbelRange_scalar`): `ρ(u) π^* = π^* (cyc_scalar e (ζ^{χ u}))`, from
  the normalisation of `e`, `markedComplementDeckAction_spec` and
  `curveJacobian_algebraicDeck_pullback`.
* `hPrimitive` (`markedComplementAbelRange_primitive`): `range π^*` is the restriction kernel of
  the complement (`markedComplementQuotient_h1`), which is the `|H|`-eigenspace of the cyclotomic
  numerator (`markedComplementQuotient_range_iff`, the rewrite chain of
  `markedComplementQuotient_numerator_eq` read as an iff); R2 (`numerator_apply_eq_iff`) at every
  `u` with marking value `1`, each with primitive character value
  (`supplierStandardCyclicMarking_primitive_of_eq_ofAdd_one`), identifies it with the field.

G32 took the primitive range from the `image` field of its part record; here R2 replaces that
field, so no G32 part record enters.

Consumer: the `hG5` binder of `Prop46.markedSchoenInput_of_route` (`Prop46SchoenBridge.lean`).
Claimed: G5 (`MarkedComplementAbelRange`) at every retained cover, marked row and tower.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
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

namespace Prop46SchoenAbelRange

/-- An element whose standard cyclic marking value is the generator `1` has a character value
that is a primitive root of the character's order.
Source: `supplierStandardCyclicMarking_kernel` (marking and character have the same kernel, so
they have the same order at every element); Mathlib `ZMod.addOrderOf_one`,
`IsPrimitiveRoot.orderOf`. -/
public theorem supplierStandardCyclicMarking_primitive_of_eq_ofAdd_one {G : Type*} [Group G]
    [Fintype G] (H : Subgroup G) (χ : H →* ℂˣ) (g : H)
    (hg : supplierStandardCyclicMarking H χ g = Multiplicative.ofAdd 1) :
    IsPrimitiveRoot ((χ g : ℂˣ) : ℂ) (orderOf χ) := by
  letI : Fintype H := Fintype.ofFinite H
  have hker : (supplierStandardCyclicMarking H χ).ker = χ.ker :=
    supplierStandardCyclicMarking_kernel H χ
  have hord : orderOf (supplierStandardCyclicMarking H χ g) = orderOf (χ g) := by
    rw [orderOf_eq_orderOf_iff]
    intro n
    rw [← map_pow, ← map_pow, ← MonoidHom.mem_ker, ← MonoidHom.mem_ker, hker]
  have h1 : orderOf (supplierStandardCyclicMarking H χ g) = orderOf χ := by
    rw [hg, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  rw [IsPrimitiveRoot.coe_units_iff, ← h1, hord]
  exact IsPrimitiveRoot.orderOf _

#print axioms supplierStandardCyclicMarking_primitive_of_eq_ofAdd_one

end Prop46SchoenAbelRange

namespace Prop46

attribute [local instance] SupplierCyclicChartTower.integralC SupplierCyclicChartTower.smoothC
  SupplierCyclicChartTower.projectiveC SupplierCyclicChartTower.integralY
  SupplierCyclicChartTower.smoothY SupplierCyclicChartTower.projectiveY

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- A class on the marked Jacobian is a quotient class exactly when the cyclotomic numerator of
the copy's term acts on it by `|H|`.
Source: G34 v1.5, §4.2, Proposition 4.6, Step 2 (`H¹(Y′)` is the kernel of restriction to the
complement `[|H′|] − N₀e′`), TeX lines 304-305 of weil-qsqrt3-v1.5.tex
(checked against source); `markedComplementQuotient_h1`,
`AbelianQuotient.ker_imageSubvariety_inclusion_pullback`,
`AbelianQuotient.projectorDifference_pullback`; template
`markedComplementQuotient_numerator_eq`. -/
public theorem markedComplementQuotient_range_iff (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount) (x : HQ (MarkedOccurrenceData.jac s).X 1) :
    x ∈ LinearMap.range (homPullback (markedComplementQuotient s j).map.hom 1) ↔
      homPullback (MarkedOccurrenceData.numerator s (row(j))).hom 1 x =
        (Nat.card (expansion.subgroup (row(j)).val) : ℚ) • x := by
  rw [(markedComplementQuotient_h1 s j).2, markedOrderedComplements_eq,
    AbelianQuotient.ker_imageSubvariety_inclusion_pullback, LinearMap.mem_ker,
    AbelianQuotient.projectorDifference_pullback, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]
  exact eq_comm

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **`hPrimitive` at the marked rows.** The range of the quotient pullback is the `ker χ`-fixed
part of `H¹` of the marked Jacobian cut by `ker Φ_m(ρ(u))` for every `u` with marking value `1`,
for the inverse-deck representation `ρ` of the cover.
Source: G34 v1.5, §4.1 (`P_χ` is the `χ`-isotypic part, `F_χ = ℚ(μ_m)` acts on it, line 228)
and §4.2, Proposition 4.6, Step 2 (lines 304-305), checked against source;
`markedComplementQuotient_range_iff`, `CyclotomicNumeratorDeck.numerator_pullback`,
`PrimitiveCyclicNumeratorFixed.numerator_apply_eq_iff` (R2),
`supplierStandardCyclicMarking_kernel`. -/
public theorem markedComplementAbelRange_primitive (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount) :
    LinearMap.range (homPullback (markedComplementQuotient s j).map.hom 1) =
      (⨅ u : (OrderedSupplierRank.chart (row(j))).H,
          ⨅ (_ : (OrderedSupplierRank.chart (row(j))).χ u = 1),
          LinearMap.eqLocus
            (curveJacobianRepresentation (markedPrintedGeometricPrymFamily.cover s).C
              (markedPrintedGeometricPrymFamily.cover s).holomorphic_action
              (u : PrintedReflectionGroup)) LinearMap.id) ⊓
        ⨅ u : (OrderedSupplierRank.chart (row(j))).H,
          ⨅ (_ : (OrderedSupplierRank.chart (row(j))).χ u = Multiplicative.ofAdd 1),
          LinearMap.ker (Polynomial.aeval
            (curveJacobianRepresentation (markedPrintedGeometricPrymFamily.cover s).C
              (markedPrintedGeometricPrymFamily.cover s).holomorphic_action
              (u : PrintedReflectionGroup))
            (Polynomial.cyclotomic (order(j)) ℚ)) := by
  have hiff : ∀ u : (OrderedSupplierRank.chart (row(j))).H,
      (OrderedSupplierRank.chart (row(j))).χ u = 1 ↔ expansion.character (row(j)) u = 1 :=
    fun u => (MonoidHom.mem_ker.symm.trans
      (SetLike.ext_iff.mp (supplierStandardCyclicMarking_kernel (expansion.subgroup (row(j)))
        (expansion.character (row(j)))) u)).trans MonoidHom.mem_ker
  have hprim : ∀ g : expansion.subgroup (row(j)).val,
      (OrderedSupplierRank.chart (row(j))).χ g = Multiplicative.ofAdd 1 →
      IsPrimitiveRoot ((expansion.character (row(j)) g : ℂˣ) : ℂ)
        (orderOf (expansion.character (row(j)))) := fun g hg =>
    Prop46SchoenAbelRange.supplierStandardCyclicMarking_primitive_of_eq_ofAdd_one
      (expansion.subgroup (row(j))) (expansion.character (row(j))) g hg
  obtain ⟨g₀, hg₀⟩ := (OrderedSupplierRank.chart (row(j))).surjective (Multiplicative.ofAdd 1)
  have hn : homPullback (MarkedOccurrenceData.numerator s (row(j))).hom 1 =
      ∑ h, (MarkedSupplierProjectors.cyclotomicCoefficient (expansion.subgroup (row(j)).val)
          (expansion.character (row(j)).val) h : ℚ) •
        curveJacobianRepresentation (markedPrintedGeometricPrymFamily.cover s).C
          (markedPrintedGeometricPrymFamily.cover s).holomorphic_action h⁻¹ :=
    CyclotomicNumeratorDeck.numerator_pullback _ _ _
  ext x
  rw [markedComplementQuotient_range_iff, hn]
  simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.mem_ker,
    LinearMap.id_apply]
  constructor
  · intro hx
    exact ⟨fun u hu => ((PrimitiveCyclicNumeratorFixed.numerator_apply_eq_iff
        (curveJacobianRepresentation (markedPrintedGeometricPrymFamily.cover s).C
          (markedPrintedGeometricPrymFamily.cover s).holomorphic_action)
        (expansion.subgroup (row(j)).val) (expansion.character (row(j)).val) g₀
        (hprim g₀ hg₀) x).mp hx).1 u ((hiff u).mp hu),
      fun g hg => ((PrimitiveCyclicNumeratorFixed.numerator_apply_eq_iff
        (curveJacobianRepresentation (markedPrintedGeometricPrymFamily.cover s).C
          (markedPrintedGeometricPrymFamily.cover s).holomorphic_action)
        (expansion.subgroup (row(j)).val) (expansion.character (row(j)).val) g
        (hprim g hg) x).mp hx).2⟩
  · rintro ⟨hfix, hcyc⟩
    exact (PrimitiveCyclicNumeratorFixed.numerator_apply_eq_iff
      (curveJacobianRepresentation (markedPrintedGeometricPrymFamily.cover s).C
        (markedPrintedGeometricPrymFamily.cover s).holomorphic_action)
      (expansion.subgroup (row(j)).val) (expansion.character (row(j)).val) g₀
      (hprim g₀ hg₀) x).mpr ⟨fun u hu => hfix u ((hiff u).mpr hu), hcyc g₀ hg₀⟩

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **`hScalar` at the marked rows.** In normalised coordinates, the inverse-deck representation
of `u` acts on quotient classes by the coordinates' cyclotomic scalar `ζ^{χ(u)}`.
Source: G34 v1.5, §4.1 (`F_χ = ℚ(μ_m)` acts on `P_χ`, line 228) and §4.2, Proposition 4.6,
Step 2 (line 305), checked against source; `MarkedComplementNormalizedCoords`,
`markedComplementDeckAction_spec`, `curveJacobian_algebraicDeck_pullback`. -/
public theorem markedComplementAbelRange_scalar (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount)
    (e : HQ (Q₀ s j).X 1 ≃ₗ[ℚ] (Fin (2 * (rank s (row(j)) / 2)) → cyc_Field (order(j))))
    (he : MarkedComplementNormalizedCoords s j e) (u : (OrderedSupplierRank.chart (row(j))).H)
    (v : HQ (Q₀ s j).X 1) :
    curveJacobianRepresentation (markedPrintedGeometricPrymFamily.cover s).C
        (markedPrintedGeometricPrymFamily.cover s).holomorphic_action (u : PrintedReflectionGroup)
        (homPullback (markedComplementQuotient s j).map.hom 1 v) =
      homPullback (markedComplementQuotient s j).map.hom 1
        (cyc_scalar e
          (SupplierDeterminant.supplier_fieldValue (OrderedSupplierRank.chart (row(j))) u) v) := by
  rw [he u]
  have h := LinearMap.congr_fun (markedComplementDeckAction_spec s j u) v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, curveJacobian_algebraicDeck_pullback] at h
  exact h

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **G5 at an arbitrary tower.** Every tower over the cover at `s` for the chart of a marked row
carries an Abel square into the marked Jacobian with its primitive ranges for every normalised
coordinate system: the deck action is the cover's inverse-deck representation. Source: G34 v1.5
(weil-qsqrt3-v1.5.tex), §4.1 (`P_χ`, `F_χ`, line 228) and Lemma 4.3, checked against source;
`supplierMarkedAbelSquare_deck_curveJacobian` (G5.1 + G5.2), `markedComplementAbelRange_primitive`,
`markedComplementAbelRange_scalar`. -/
public theorem markedComplementAbelRange_at (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount) {h : ℕ}
    (R : SupplierCyclicChartTower (markedPrintedGeometricPrymFamily.cover s)
      (OrderedSupplierRank.chart (row(j))) h) :
    ∃ Sq : SupplierMarkedAbelSquare R (MarkedOccurrenceData.jac s).X,
      ∀ e : HQ (Q₀ s j).X 1 ≃ₗ[ℚ] (Fin (2 * (rank s (row(j)) / 2)) → cyc_Field (order(j))),
        MarkedComplementNormalizedCoords s j e →
        Nonempty (SupplierMarkedPrimitiveRange R (Q₀ s j).X e
          (MarkedOccurrenceData.jac s).X Sq.jC (markedComplementQuotient s j).map.hom) := by
  obtain ⟨Sq, hInv, hDeck⟩ :=
    SupplierSchoenRouteAbelSquare.supplierMarkedAbelSquare_deck_curveJacobian R
  exact ⟨Sq, fun e he => ⟨
    { deck := fun u => curveJacobianRepresentation (markedPrintedGeometricPrymFamily.cover s).C
        (markedPrintedGeometricPrymFamily.cover s).holomorphic_action (u : PrintedReflectionGroup)
      hInvariant := hInv
      hDeck := hDeck
      hPrimitive := markedComplementAbelRange_primitive s j
      hScalar := markedComplementAbelRange_scalar s j e he }⟩⟩

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **G5.4 (the G5 holder).** The Schoen bridge's unit G5 holds: at the chosen tower of every
marked row, an Abel square into the marked Jacobian with its primitive ranges for every
normalised coordinate system.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1 (`P_χ`, `F_χ`, line 228) and Lemma 4.3, checked
against source; `markedComplementAbelRange_at`. -/
public theorem markedComplementAbelRange_holds : MarkedComplementAbelRange :=
  fun hT s j => markedComplementAbelRange_at s j (markedSchoenTowers hT s j)

#print axioms markedComplementQuotient_range_iff
#print axioms markedComplementAbelRange_primitive
#print axioms markedComplementAbelRange_scalar
#print axioms markedComplementAbelRange_at
#print axioms markedComplementAbelRange_holds

end Prop46

end HodgeLean.Foundations.Program.G34Native
