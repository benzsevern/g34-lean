module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46SchoenBridge
public import HodgeLean.Papers.G34.Assembly.Prop46EigenDims
public import HodgeLean.Foundations.Library.Representation.PrimitiveCyclicCharacterFactor
public import HodgeLean.Foundations.Program.CyclotomicCoordinates

/-!
# The G7 holder of the Schoen bridge: the deck action factors through the character

Steps G7.2 and G7.3.

* **G7.2** (`markedComplementDeckAction_eq_of_character_eq`): the quotient deck action
  `markedComplementDeckAction s j` of the selected quotient factors through the character of the
  row: two subgroup elements with the same character value act in the same way, and the action
  of `g ^ n` is the `n`-th power of the action of `g`. Both sides intertwine the deck pullback
  through the injective quotient pullback `π^*` (`markedComplementDeckAction_spec`, `_unique`);
  on `range π^*` the cyclotomic numerator acts by `|H|` (`markedComplementQuotient_numerator_eq`),
  so R1 (`PrimitiveCyclicCharacterFactor.apply_eq_of_character_eq`) applies to
  `curveJacobianRepresentation`; powers follow from `map_pow` of the representation.
* **G7.3** (`markedComplementGeneratorTwist_holds : MarkedComplementGeneratorTwist`): the value
  `a` of the chart marking at `canonicalGenerator j` is a unit mod `m`
  (`canonicalGenerator_marking_coprime`); twisting by `σ⁻¹` with `σ(ζ) = ζ^{a⁻¹}` turns
  coordinates in which `ζ` acts as the deck action of `canonicalGenerator j` into normalised
  coordinates.

Consumer: the `hG7` binder of `Prop46.markedSchoenInput_of_route` (`Prop46SchoenBridge.lean`).
Claimed: G7 (`MarkedComplementGeneratorTwist`) at every retained cover and marked row.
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

namespace Prop46SchoenGeneratorTwist

/-- The standard cyclic marking of a character takes a unit value at every element whose
character value is a primitive root of the character's order.
Source: `supplierStandardCyclicMarking_kernel` (marking and character have the same kernel, so
the marking value has additive order `orderOf χ`); Mathlib `ZMod.addOrderOf_coe`. -/
public theorem supplierStandardCyclicMarking_coprime_of_primitive {G : Type*} [Group G]
    [Fintype G] (H : Subgroup G) (χ : H →* ℂˣ) (g : H)
    (hg : IsPrimitiveRoot ((χ g : ℂˣ) : ℂ) (orderOf χ)) :
    Nat.Coprime (Multiplicative.toAdd (supplierStandardCyclicMarking H χ g)).val (orderOf χ) := by
  letI : Fintype H := Fintype.ofFinite H
  have hm : orderOf χ ≠ 0 := (supplier_character_order H χ).1.ne'
  haveI : NeZero (orderOf χ) := ⟨hm⟩
  have hker : (supplierStandardCyclicMarking H χ).ker = χ.ker :=
    supplierStandardCyclicMarking_kernel H χ
  have hord : orderOf (supplierStandardCyclicMarking H χ g) = orderOf (χ g) := by
    rw [orderOf_eq_orderOf_iff]
    intro n
    rw [← map_pow, ← map_pow, ← MonoidHom.mem_ker, ← MonoidHom.mem_ker, hker]
  have hprim := (IsPrimitiveRoot.coe_units_iff.mp hg).eq_orderOf
  have hadd : addOrderOf (Multiplicative.toAdd (supplierStandardCyclicMarking H χ g)) =
      orderOf χ := by
    rw [← orderOf_ofAdd_eq_addOrderOf]
    exact hord.trans hprim.symm
  rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd (supplierStandardCyclicMarking H χ g)),
    ZMod.addOrderOf_coe _ hm] at hadd
  exact Nat.Coprime.symm ((Nat.div_eq_self.mp hadd).resolve_left hm)

/-- If the marking value `a` of `g` is a unit, then `g ^ (a⁻¹ · ψ(u))` has the marking value
of `u`.
Source: `map_pow`; `a⁻¹ a = 1` in `ZMod m`. -/
public theorem marking_pow_inv_mul {K : Type*} [Group K] {m : ℕ} [NeZero m]
    (ψ : K →* Multiplicative (ZMod m)) (g u : K)
    (hg : Nat.Coprime (Multiplicative.toAdd (ψ g)).val m) :
    ψ (g ^ ((((ZMod.unitOfCoprime _ hg)⁻¹ : (ZMod m)ˣ) : ZMod m).val *
        (Multiplicative.toAdd (ψ u)).val)) = ψ u := by
  apply Multiplicative.toAdd.injective
  have ha : ((ZMod.unitOfCoprime _ hg : (ZMod m)ˣ) : ZMod m) = Multiplicative.toAdd (ψ g) := by
    rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
  have hinv : (((ZMod.unitOfCoprime _ hg)⁻¹ : (ZMod m)ˣ) : ZMod m) *
      Multiplicative.toAdd (ψ g) = 1 := by
    calc _ = (((ZMod.unitOfCoprime _ hg)⁻¹ : (ZMod m)ˣ) : ZMod m) *
          ((ZMod.unitOfCoprime _ hg : (ZMod m)ˣ) : ZMod m) := by rw [ha]
      _ = 1 := Units.inv_mul _
  rw [map_pow, toAdd_pow, nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val, mul_right_comm, hinv, one_mul]

#print axioms supplierStandardCyclicMarking_coprime_of_primitive
#print axioms marking_pow_inv_mul

end Prop46SchoenGeneratorTwist

namespace Prop46

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Two subgroup elements with the same character value have the same quotient deck action.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1 (`H` acts on `P_χ` through `χ`, line 228) and
§4.2, Proposition 4.6, Step 2 (line 305), checked against source;
`markedComplementDeckAction_unique`, `markedComplementQuotient_numerator_eq`,
`PrimitiveCyclicCharacterFactor.apply_eq_of_character_eq`. -/
public theorem markedComplementDeckAction_congr_character (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount) {u v : expansion.subgroup (row(j))}
    (huv : expansion.character (row(j)) u = expansion.character (row(j)) v) :
    markedComplementDeckAction s j u = markedComplementDeckAction s j v := by
  refine markedComplementDeckAction_unique s j v _ (LinearMap.ext fun w => ?_)
  have hu := LinearMap.congr_fun (markedComplementDeckAction_spec s j u) w
  refine Eq.trans ?_ hu
  rw [LinearMap.comp_apply, LinearMap.comp_apply, curveJacobian_algebraicDeck_pullback,
    curveJacobian_algebraicDeck_pullback]
  have hn : homPullback (MarkedOccurrenceData.numerator s (row(j))).hom 1 =
      ∑ h, (MarkedSupplierProjectors.cyclotomicCoefficient (expansion.subgroup (row(j)).val)
          (expansion.character (row(j)).val) h : ℚ) •
        curveJacobianRepresentation (markedPrintedGeometricPrymFamily.cover s).C
          (markedPrintedGeometricPrymFamily.cover s).holomorphic_action h⁻¹ :=
    CyclotomicNumeratorDeck.numerator_pullback _ _ _
  have hx := markedComplementQuotient_numerator_eq s j w
  rw [hn] at hx
  exact (PrimitiveCyclicCharacterFactor.apply_eq_of_character_eq
    (curveJacobianRepresentation (markedPrintedGeometricPrymFamily.cover s).C
      (markedPrintedGeometricPrymFamily.cover s).holomorphic_action)
    (expansion.subgroup (row(j)).val) (expansion.character (row(j)).val) huv
    Nat.card_pos.ne' hx).symm

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The quotient deck action of `g ^ n` is the `n`-th power of the action of `g`.
Source: `markedComplementDeckAction_unique`, `markedComplementDeckAction_spec`;
`curveJacobianRepresentation` is a monoid hom (`map_pow`). -/
public theorem markedComplementDeckAction_pow (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount) (g : expansion.subgroup (row(j))) (n : ℕ) :
    markedComplementDeckAction s j (g ^ n) = markedComplementDeckAction s j g ^ n := by
  refine (markedComplementDeckAction_unique s j (g ^ n) _ ?_).symm
  have h := Module.End.commute_pow_left_of_commute (markedComplementDeckAction_spec s j g) n
  rw [curveJacobian_algebraicDeck_pullback] at h ⊢
  rw [Subgroup.coe_pow, map_pow]
  exact h

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **G7.2.** The quotient deck action factors through the character of the row: elements with the
same character value act in the same way, and powers act by powers. Source: G34 v1.5
(weil-qsqrt3-v1.5.tex), §4.1 (`H` acts on `P_χ` through `χ`, `F_χ = ℚ(μ_m)`, line 228) and §4.2,
Proposition 4.6, Step 2 (line 305), checked against source;
`markedComplementDeckAction_congr_character`, `markedComplementDeckAction_pow`. -/
public theorem markedComplementDeckAction_eq_of_character_eq (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount) :
    (∀ u v : expansion.subgroup (row(j)),
        expansion.character (row(j)) u = expansion.character (row(j)) v →
          markedComplementDeckAction s j u = markedComplementDeckAction s j v) ∧
      ∀ (g : expansion.subgroup (row(j))) (n : ℕ),
        markedComplementDeckAction s j (g ^ n) = markedComplementDeckAction s j g ^ n :=
  ⟨fun _ _ huv => markedComplementDeckAction_congr_character s j huv,
    markedComplementDeckAction_pow s j⟩

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Two subgroup elements with the same value of the chart marking have the same quotient deck
action.
Source: `supplierStandardCyclicMarking_value` (the character is the standard additive
character of the marking) and `markedComplementDeckAction_congr_character`. -/
public theorem markedComplementDeckAction_congr_marking (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount) {u v : expansion.subgroup (row(j))}
    (huv : (OrderedSupplierRank.chart (row(j))).χ u = (OrderedSupplierRank.chart (row(j))).χ v) :
    markedComplementDeckAction s j u = markedComplementDeckAction s j v := by
  refine markedComplementDeckAction_congr_character s j (Units.ext ?_)
  letI : Fintype (expansion.subgroup (row(j))) := Fintype.ofFinite _
  have hu := supplierStandardCyclicMarking_value (expansion.subgroup (row(j)))
    (expansion.character (row(j))) u
  have hv := supplierStandardCyclicMarking_value (expansion.subgroup (row(j)))
    (expansion.character (row(j))) v
  rw [hu, hv]
  exact congrArg (fun x => supplierStdAddChar (expansion.subgroup (row(j)))
    (expansion.character (row(j))) (Multiplicative.toAdd x)) huv

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The value of the chart marking at the canonical generator is a unit mod the chart order.
Source: `canonicalGenerator_primitive` (the character value is a primitive `m`-th root),
`supplierStandardCyclicMarking_kernel` (marking and character have the same kernel), so the
marking value has additive order `m`; Mathlib `ZMod.addOrderOf_coe`. -/
public theorem canonicalGenerator_marking_coprime (j : Fin markedOrderedComplementCount) :
    Nat.Coprime (Multiplicative.toAdd
      ((OrderedSupplierRank.chart (row(j))).χ (canonicalGenerator j))).val (order(j)) :=
  Prop46SchoenGeneratorTwist.supplierStandardCyclicMarking_coprime_of_primitive
    (expansion.subgroup (row(j))) (expansion.character (row(j))) (canonicalGenerator j)
    (canonicalGenerator_primitive j)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **G7.3 (the G7 holder).** Coordinates in which `ζ_m` acts as the quotient deck action of the
canonical generator become normalised after a Galois twist. With `a` the marking value of the
canonical generator (a unit mod `m`) and `σ(ζ) = ζ^{a⁻¹}`, the twist by `σ⁻¹` makes `ζ` act as
`T^{a⁻¹}`, so `ζ^{χ(u)}` acts as `T^{a⁻¹ χ(u)}`, the deck action of an element with the marking
value of `u` (G7.2). Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1 (`χ` has order `m`,
`F_χ = ℚ(μ_m)`, line 228) and §4.2, Proposition 4.6, Step 2 (line 305), checked against source;
`cyc_scalar_twist`, `cyc_scalar_zeta_pow`, `markedComplementDeckAction_pow`,
`markedComplementDeckAction_congr_marking`; Mathlib `IsCyclotomicExtension.autEquivPow`. -/
public theorem markedComplementGeneratorTwist_holds : MarkedComplementGeneratorTwist := by
  intro s j e he
  let a₀ : (ZMod (order(j)))ˣ := ZMod.unitOfCoprime _ (canonicalGenerator_marking_coprime j)
  let σ : cyc_Field (order(j)) ≃ₐ[ℚ] cyc_Field (order(j)) :=
    (IsCyclotomicExtension.autEquivPow (cyc_Field (order(j)))
      (Polynomial.cyclotomic.irreducible_rat (NeZero.pos (order(j))))).symm a₀⁻¹
  have hσ : σ (IsCyclotomicExtension.zeta (order(j)) ℚ (cyc_Field (order(j)))) =
      IsCyclotomicExtension.zeta (order(j)) ℚ (cyc_Field (order(j))) ^
        ((a₀⁻¹ : (ZMod (order(j)))ˣ) : ZMod (order(j))).val :=
    IsCyclotomicExtension.autEquivPow_symm_apply_zeta (cyc_Field (order(j)))
      (Polynomial.cyclotomic.irreducible_rat (NeZero.pos (order(j)))) a₀⁻¹
  have h1 := cyc_scalar_twist σ.symm e
    (σ (IsCyclotomicExtension.zeta (order(j)) ℚ (cyc_Field (order(j)))))
  rw [σ.symm_apply_apply, hσ, cyc_scalar_zeta_pow e _ he] at h1
  refine ⟨σ.symm, fun u => ?_⟩
  have h2 := cyc_scalar_zeta_pow (cyc_twist σ.symm e) _ h1
    (Multiplicative.toAdd ((OrderedSupplierRank.chart (row(j))).χ u)).val
  rw [← pow_mul, ← markedComplementDeckAction_pow] at h2
  exact h2.trans (markedComplementDeckAction_congr_marking s j
    (Prop46SchoenGeneratorTwist.marking_pow_inv_mul (OrderedSupplierRank.chart (row(j))).χ
      (canonicalGenerator j) u (canonicalGenerator_marking_coprime j)))

#print axioms markedComplementDeckAction_congr_character
#print axioms markedComplementDeckAction_pow
#print axioms markedComplementDeckAction_eq_of_character_eq
#print axioms markedComplementDeckAction_congr_marking
#print axioms canonicalGenerator_marking_coprime
#print axioms markedComplementGeneratorTwist_holds

end Prop46

end HodgeLean.Foundations.Program.G34Native
