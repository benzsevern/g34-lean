module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedT1NamedOperators
import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingFixedAmbient
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePlaneStabilityActionProofs
public import HodgeLean.Foundations.Program.G34Native.PrintedQuadraticSupport
import HodgeLean.Foundations.Program.G34Native.PrintedFibreEvaluation

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

open MarkedCompactTotal (printed_fibre_monodromy_agreement_actual)
open MarkedFullBaseGlobalSheet (centreCover global_projection_isCoveringMap)
open MarkedPrintedBaseComparison (fullBaseIndex fullBasePeriods)

local notation "covering" => global_projection_isCoveringMap
local notation "monodromy" => printed_fibre_monodromy_agreement_actual
local notation "walks" => (printedCommonWindow_hasWalks covering monodromy)
local notation "periods" => (fullBasePeriods covering monodromy walks)
local notation "numerator" => (MarkedFullBasePrymTransport.numerator covering monodromy walks)
local notation "quadratic" => (fun b ↦ AddMonoidHom.toIntLinearMap
  (b4_groupEnd ℂ (C := GaloisCurveCover.C (centreCover b))
    (CurveFactorData.quadratic_coefficient
      (GeometricPrymFamily.factor markedPrintedGeometricPrymFamily (fullBaseIndex b)))))

open MarkedPrintedUnitSlit (point select)

local notation "slitMark" =>
  (MarkedFullBasePrymTransport.slitAmbientMark covering monodromy walks)

set_option maxHeartbeats 400000 in
/-- Apply the T1 lattice assembly to the named pair and recover its action law.
Source: G34 v1.5, §3.2, Definition 3.2 and Lemma 3.5 (checked against source). -/
public theorem marked_t1_named_prym_lattice_check :
    ∃ (H : b2_LatticeLocalSystem (boundary_punctured 17))
      (e : ∀ b, H.fiber b ≃+ b63l_saturation (LinearMap.range (numerator b)))
      (J : ∀ b, Module.End ℤ (H.fiber b)),
      ∀ b (x : H.fiber b),
        (e b (J b x) : (periods).fiber b) = quadratic b (e b x : (periods).fiber b) := by
  have assembled := marked_relative_prym_lattice select markedRootPlumbingRadius
    (fun b hb ↦ (point b hb).property) periods numerator quadratic
    (fun p x ↦ marked_t1_named_numerator_flat p x)
    (fun p x ↦ marked_t1_named_quadratic_flat p x)
    marked_t1_named_commute slitMark
    (MarkedFullBasePlaneStabilityActionProofs.slitAmbient_numerator covering monodromy walks)
  obtain ⟨H, e, J, _, hJ, _⟩ := assembled
  exact ⟨H, e, J, hJ⟩

local notation "reference" => (boundary_cover 17 (fun _ ↦ markedRootPlumbingReference))

local notation "refPos" => marked_root_plumbing_reference_pos
local notation "refIndex" => (select (point reference refPos))
local notation "refMark" => (slitMark reference refPos)

set_option maxHeartbeats 400000 in
private theorem selected_basis_evaluation (i : PrintedCoverIndex) :
    let D := markedPrintedGeometricPrymFamily.cover i
    let Q := markedPrintedGeometricPrymFamily.factor i
    ∃ y : b3_periodLattice ℂ D.C,
      y ≠ 0 ∧ b4_groupEnd ℂ Q.coefficient y = printedPrimitiveDenominator • y := by
  let D := markedPrintedGeometricPrymFamily.cover i
  let Q := markedPrintedGeometricPrymFamily.factor i
  let Λ := Q.lattice D
  let : Module.Finite ℤ (b3_periodLattice ℂ D.C) :=
    b3_periodLattice_finite (Module.finrank_self ℂ)
  let : Module.Free ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_free
  let : Module.Finite ℤ Λ := Module.Finite.of_injective Λ.subtype Subtype.val_injective
  let : Module.Free ℤ Λ := Module.Free.of_basis
    (Submodule.basisOfPid (Module.Free.chooseBasis ℤ (b3_periodLattice ℂ D.C)) Λ).2
  let B := Module.finBasisOfFinrankEq ℤ Λ (markedPrintedGeometricPrymFamily.rank i)
  let y := B 0
  exact ⟨y.val, fun hz ↦ B.ne_zero 0 (Subtype.ext hz),
    (mem_projectorLattice _ _ _).mp y.property⟩

private theorem printed_denominator_ge_two : 2 ≤ printedPrimitiveDenominator := by
  rw [printedPrimitiveDenominator]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_left 2 (Nat.pos_of_ne_zero printedCharacterDenominator_ne_zero))
    (Nat.pos_of_ne_zero Fintype.card_ne_zero)

private theorem pullback_evaluation
    {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module.IsTorsionFree ℤ W]
    (M : V ≃ₗ[ℤ] W) (a : Module.End ℤ V) (A : W →+ W)
    (compat : ∀ x, M (a x) = A (M x))
    (N : ℕ) (hN : 2 ≤ N) (y : W) (hy : y ≠ 0) (hval : A y = N • y) :
    ∃ x : V, (x ≠ 0 ∧ a x = N • x ∧ a x ≠ 0) ∧
      M ((LinearMap.id : Module.End ℤ V) x) ≠ A (M x) := by
  let x := M.symm y
  have hx : M x = y := M.apply_symm_apply y
  have hcalc : M (a x) = N • y := (compat x).trans ((congrArg A hx).trans hval)
  have hcalcZ : M (a x) = (N : ℤ) • y :=
    hcalc.trans (Nat.cast_smul_eq_nsmul ℤ N y).symm
  refine ⟨x, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro hz
    exact hy (hx.symm.trans ((congrArg M hz).trans (map_zero M)))
  · exact M.injective (hcalc.trans (((congrArg (N • ·) hx).symm).trans (map_nsmul M N x).symm))
  · intro hz
    exact smul_ne_zero (show (N : ℤ) ≠ 0 by omega) hy
      (hcalcZ.symm.trans ((congrArg M hz).trans (map_zero M)))
  · intro he
    change M x = A (M x) at he
    have hscalar : (N : ℤ) • y = y := hcalcZ.symm.trans ((compat x).trans (he.symm.trans hx))
    exact smul_ne_zero (show (N : ℤ) - 1 ≠ 0 by omega) hy
      ((sub_smul _ _ _).trans (sub_eq_zero.mpr (hscalar.trans (one_smul ℤ _).symm)))

local notation "coefficientAt" i =>
  (b4_groupEnd ℂ (C := GaloisCurveCover.C
    (GeometricPrymFamily.cover markedPrintedGeometricPrymFamily i))
    (CurveFactorData.coefficient
      (GeometricPrymFamily.factor markedPrintedGeometricPrymFamily i)))

set_option maxHeartbeats 400000 in
private theorem evaluation_at_index
    {V : Type} [AddCommGroup V] (i : PrintedCoverIndex)
    (M : V ≃ₗ[ℤ] b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover i).C)
    (a : Module.End ℤ V) (compat : ∀ x, M (a x) = (coefficientAt i) (M x)) :
    ∃ x : V, (x ≠ 0 ∧ a x = printedPrimitiveDenominator • x ∧ a x ≠ 0) ∧
      M ((LinearMap.id : Module.End ℤ V) x) ≠ (coefficientAt i) (M x) := by
  refine (selected_basis_evaluation i).elim ?_
  intro y hy
  exact pullback_evaluation M a (coefficientAt i) compat printedPrimitiveDenominator
    printed_denominator_ge_two y hy.1 hy.2

local notation "refCoefficient" => (coefficientAt refIndex)

set_option maxHeartbeats 400000 in
private theorem reference_evaluation :
    ∃ x : (periods).fiber reference,
      (x ≠ 0 ∧ numerator reference x = printedPrimitiveDenominator • x ∧
        numerator reference x ≠ 0) ∧
      refMark ((LinearMap.id : Module.End ℤ ((periods).fiber reference)) x) ≠
        refCoefficient (refMark x) := by
  exact evaluation_at_index refIndex refMark (numerator reference)
    (MarkedFullBasePlaneStabilityActionProofs.slitAmbient_numerator covering monodromy walks
      reference refPos)

/-- Evaluate the named numerator on the first basis vector of the selected
reference factor lattice, pulled back along the slit marking.
Source: G34 v1.5, §3.2, Definition 3.2 (checked against source). -/
public theorem marked_t1_named_numerator_reference_check :
    ∃ x : (periods).fiber reference,
      x ≠ 0 ∧ numerator reference x = printedPrimitiveDenominator • x ∧
      numerator reference x ≠ 0 :=
  reference_evaluation.imp (fun _ h ↦ h.1)

/-- The identity violates the ambient numerator equation at the positive reference.
Source: G34 v1.5, §3.2, Definition 3.2 (checked against source). -/
public theorem marked_t1_identity_reference_falsifier :
    ∃ x : (periods).fiber reference,
      refMark ((LinearMap.id : Module.End ℤ ((periods).fiber reference)) x) ≠
        refCoefficient (refMark x) :=
  reference_evaluation.imp (fun _ h ↦ h.2)

local notation "refCover" => (markedPrintedGeometricPrymFamily.cover refIndex)
local notation "refFactor" => (markedPrintedGeometricPrymFamily.factor refIndex)
local notation "refQuadratic" =>
  (b4_groupEnd ℂ (C := GaloisCurveCover.C refCover)
    (CurveFactorData.quadratic_coefficient refFactor))
local notation "refU" => (curvePeriodAction refCover printedQuadraticScalar)
local notation "refV" => (curvePeriodAction refCover printedQuadraticScalar⁻¹)

private theorem pullback_quadratic_reference
    {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module.IsTorsionFree ℤ W]
    (M : V ≃ₗ[ℤ] W) (a j : Module.End ℤ V) (A J : W →+ W)
    (ha : ∀ x, M (a x) = A (M x)) (hj : ∀ x, M (j x) = J (M x))
    (N : ℕ) (hN : N ≠ 0) (y u v : W) (hy : y ≠ 0)
    (hA : A y = N • y) (hJ : J y = u - v) (hsq : J (J y) = (-3 : ℤ) • y)
    (hcomm : A (J y) = J (A y)) :
    let x := M.symm y
    (M (j x) = u - v ∧ u - v ≠ v - u ∧ u - v ≠ 0 ∧ u - v ≠ y) ∧
    (M (a (j x)) = N • (u - v) ∧ M (j (a x)) = N • (u - v) ∧ N • (u - v) ≠ 0) := by
  let x := M.symm y
  have hx : M x = y := M.apply_symm_apply y
  have hJ0 : J y ≠ 0 := by
    intro hz
    exact smul_ne_zero (by decide : (-3 : ℤ) ≠ 0) hy
      (hsq.symm.trans ((congrArg J hz).trans (map_zero J)))
  have hJ1 : J y ≠ y := by
    intro h
    have hs : (-3 : ℤ) • y = y := hsq.symm.trans ((congrArg J h).trans h)
    exact smul_ne_zero (by decide : (-3 : ℤ) - 1 ≠ 0) hy
      ((sub_smul _ _ _).trans (sub_eq_zero.mpr (hs.trans (one_smul ℤ y).symm)))
  have hsign : J y ≠ -(J y) := by
    intro h
    exact smul_ne_zero (by decide : (2 : ℤ) ≠ 0) hJ0
      ((two_zsmul _).trans (eq_neg_iff_add_eq_zero.mp h))
  have hqx : M (j x) = J y := (hj x).trans (congrArg J hx)
  have hax : M (a x) = A y := (ha x).trans (congrArg A hx)
  have hscalar : J (A y) = N • (u - v) := by
    rw [hA, map_nsmul, hJ]
  have hvalue : u - v ≠ 0 := hJ ▸ hJ0
  refine ⟨⟨hqx.trans hJ, ?_, hvalue, hJ ▸ hJ1⟩, ?_, ?_, ?_⟩
  · intro h
    exact hsign (hJ.trans (h.trans ((neg_sub u v).symm.trans (congrArg Neg.neg hJ.symm))))
  · exact (ha (j x)).trans ((congrArg A hqx).trans (hcomm.trans hscalar))
  · exact (hj (a x)).trans ((congrArg J hax).trans hscalar)
  · rw [← Nat.cast_smul_eq_nsmul ℤ]
    exact smul_ne_zero (show (N : ℤ) ≠ 0 by omega) hvalue


/-- Pull the selected basis representative back to the saturated image.
Source: G34 v1.5, §3.2, Definition 3.2 (checked against source). -/
theorem preimage_mem_saturation_of_period
    {T W : Type*} [AddCommGroup T] [AddCommGroup W]
    (projector : Module.End ℤ T) (mark : T ≃ₗ[ℤ] W) (action : W →+ W)
    (hmark : ∀ x, mark (projector x) = action (mark x))
    (N : ℕ) (hN : N ≠ 0) (y : W) (hy : action y = N • y) :
    mark.symm y ∈ b63l_saturation (LinearMap.range projector) := by
  let x := mark.symm y
  have hx : mark x = y := mark.apply_symm_apply y
  have hax : projector x = N • x := by
    apply mark.injective
    rw [hmark, map_nsmul, hx, hy]
  exact ⟨(N : ℤ), by exact_mod_cast hN, ⟨x, hax.trans (Nat.cast_smul_eq_nsmul ℤ _ _).symm⟩⟩

private theorem pullback_saturated_evaluation
    {T W : Type*} [AddCommGroup T] [AddCommGroup W]
    (projector operator : Module.End ℤ T) (mark : T ≃ₗ[ℤ] W)
    (A U V : W →+ W) (ha : ∀ x, mark (projector x) = A (mark x))
    (N : ℕ) (hN : N ≠ 0) (y : W) (hy : y ≠ 0) (hA : A y = N • y)
    (hJ : mark (operator (mark.symm y)) = U y - V y)
    (hreversed : U y - V y ≠ V y - U y) (hzero : U y - V y ≠ 0)
    (hidentity : U y - V y ≠ y) :
    ∃ z : b63l_saturation (LinearMap.range projector),
      let v := mark z.val
      v ≠ 0 ∧ mark (operator z.val) = U v - V v ∧
      U v - V v ≠ V v - U v ∧ U v - V v ≠ 0 ∧ U v - V v ≠ v := by
  let z : b63l_saturation (LinearMap.range projector) :=
    ⟨mark.symm y, preimage_mem_saturation_of_period projector mark A ha N hN y hA⟩
  have hz : mark z.val = y := mark.apply_symm_apply y
  refine ⟨z, ?_⟩
  dsimp only
  rw [hz]
  exact ⟨hy, hJ, hreversed, hzero, hidentity⟩

set_option maxHeartbeats 400000 in
private theorem quadratic_reference_basis_evaluation :
    ∃ y : b3_periodLattice ℂ (refCover).C,
      y ≠ 0 ∧ refCoefficient y = printedPrimitiveDenominator • y ∧
      refQuadratic y = refU y - refV y ∧
      let x := (refMark).symm y
      (refMark (quadratic reference x) = refU y - refV y ∧
        refU y - refV y ≠ refV y - refU y ∧ refU y - refV y ≠ 0 ∧
        refU y - refV y ≠ y) ∧
      (refMark (numerator reference (quadratic reference x)) =
          printedPrimitiveDenominator • (refU y - refV y) ∧
        refMark (quadratic reference (numerator reference x)) =
          printedPrimitiveDenominator • (refU y - refV y) ∧
        printedPrimitiveDenominator • (refU y - refV y) ≠ 0) := by
  refine (selected_basis_evaluation refIndex).elim ?_
  intro y h
  have hA : refCoefficient y = printedPrimitiveDenominator • y := h.2
  let yFactor : (refFactor).lattice refCover := ⟨y,
    (mem_projectorLattice refCoefficient printedPrimitiveDenominator y).mpr hA⟩
  have hsq : refQuadratic (refQuadratic y) = (-3 : ℤ) • y :=
    (refFactor).quadratic_sq yFactor
  have hJ : refQuadratic y = refU y - refV y :=
    printedQuadraticCoefficient_apply refCover y
  exact ⟨y, h.1, hA, hJ, pullback_quadratic_reference refMark (numerator reference) (quadratic reference)
    refCoefficient refQuadratic
    (MarkedFullBasePlaneStabilityActionProofs.slitAmbient_numerator covering monodromy walks
      reference refPos)
    (MarkedFullBasePlaneStabilityActionProofs.slitAmbient_quadratic covering monodromy walks
      reference refPos)
    printedPrimitiveDenominator (by have hN := printed_denominator_ge_two; omega)
    y (refU y) (refV y) h.1 hA hJ hsq ((refFactor).commutes y)⟩

set_option maxHeartbeats 400000 in
private theorem quadratic_reference_evaluation :
    ∃ y : b3_periodLattice ℂ (refCover).C,
      let x := (refMark).symm y
      (refMark (quadratic reference x) = refU y - refV y ∧
        refU y - refV y ≠ refV y - refU y ∧ refU y - refV y ≠ 0 ∧
        refU y - refV y ≠ y) ∧
      (refMark (numerator reference (quadratic reference x)) =
          printedPrimitiveDenominator • (refU y - refV y) ∧
        refMark (quadratic reference (numerator reference x)) =
          printedPrimitiveDenominator • (refU y - refV y) ∧
        printedPrimitiveDenominator • (refU y - refV y) ≠ 0) :=
  quadratic_reference_basis_evaluation.imp (fun _ h ↦ h.2.2.2)

set_option maxHeartbeats 400000 in
/-- Evaluate the quadratic operator on a saturated representative of the printed reference.
Source: G34 v1.5, §3.2, Definition 3.2 and Lemma 3.3 (checked against source). -/
public theorem printed_saturated_quadratic_evaluation :
    ∃ z : b63l_saturation (LinearMap.range (numerator reference)),
      let y := refMark z.val
      y ≠ 0 ∧ refMark (quadratic reference z.val) = refU y - refV y ∧
      refU y - refV y ≠ refV y - refU y ∧ refU y - refV y ≠ 0 ∧ refU y - refV y ≠ y := by
  refine quadratic_reference_basis_evaluation.elim ?_
  intro y h
  have hN : printedPrimitiveDenominator ≠ 0 := by
    have := printed_denominator_ge_two
    omega
  obtain ⟨hy, hA, _, ⟨hJ, hrev, hzero, hid⟩, _⟩ := h
  exact pullback_saturated_evaluation (numerator reference) (quadratic reference) refMark
    refCoefficient refU refV
    (MarkedFullBasePlaneStabilityActionProofs.slitAmbient_numerator covering monodromy walks
      reference refPos)
    printedPrimitiveDenominator hN y hy hA hJ hrev hzero hid

namespace PrintedFibreEvaluationChecks

/-- The two fixed-ambient actions evaluated on the pullback of one basis period.
Source: G34 v1.5, §3.2, Definition 3.2 and Lemma 3.3 (checked against source). -/
@[irreducible] public def FixedAmbientReferenceEvaluation
    {T W : Type*} [AddCommGroup T] [AddCommGroup W]
    (mark : T ≃ₗ[ℤ] W) (a j : Module.End ℤ T) (A J U V : W →+ W) (N : ℕ) : Prop :=
  ∃ y : W,
    let x := mark.symm y
    y ≠ 0 ∧ mark (a x) = N • y ∧ A y = N • y ∧
    mark (j x) = U y - V y ∧ J y = U y - V y ∧
    U y - V y ≠ 0 ∧ U y - V y ≠ y ∧ U y - V y ≠ V y - U y

public theorem fixedAmbientReferenceEvaluation_iff
    {T W : Type*} [AddCommGroup T] [AddCommGroup W]
    (mark : T ≃ₗ[ℤ] W) (a j : Module.End ℤ T) (A J U V : W →+ W) (N : ℕ) :
    FixedAmbientReferenceEvaluation mark a j A J U V N ↔
      ∃ y : W,
        let x := mark.symm y
        y ≠ 0 ∧ mark (a x) = N • y ∧ A y = N • y ∧
        mark (j x) = U y - V y ∧ J y = U y - V y ∧
        U y - V y ≠ 0 ∧ U y - V y ≠ y ∧ U y - V y ≠ V y - U y := by
  rw [FixedAmbientReferenceEvaluation]

private theorem fixedAmbientReferenceEvaluation_of_mark
    {T W : Type*} [AddCommGroup T] [AddCommGroup W]
    (mark : T ≃ₗ[ℤ] W) (a j : Module.End ℤ T) (A J U V : W →+ W) (N : ℕ)
    (ha : ∀ x, mark (a x) = A (mark x))
    (y : W) (hy : y ≠ 0) (hA : A y = N • y) (hJ : J y = U y - V y)
    (hj : mark (j (mark.symm y)) = U y - V y)
    (hzero : U y - V y ≠ 0) (hid : U y - V y ≠ y) (hrev : U y - V y ≠ V y - U y) :
    FixedAmbientReferenceEvaluation mark a j A J U V N := by
  rw [fixedAmbientReferenceEvaluation_iff]
  have hax := ha (mark.symm y)
  rw [mark.apply_symm_apply] at hax
  exact ⟨y, hy, hax.trans hA, hA, hj, hJ, hzero, hid, hrev⟩

set_option maxHeartbeats 400000 in
/-- Evaluate both actual period operators under the fixed ambient marking.
Source: G34 v1.5, §3.2, Definition 3.2 and Lemma 3.3 (checked against source). -/
public theorem fixedAmbient_actualAgreement_reference_evaluation :
    ∃ a j : ∀ b, Module.End ℤ ((periods).fiber b),
      FixedAmbientReferenceEvaluation refMark (a reference) (j reference)
        refCoefficient refQuadratic refU refV printedPrimitiveDenominator := by
  refine ⟨numerator, quadratic, quadratic_reference_basis_evaluation.elim ?_⟩
  intro y h
  obtain ⟨hy, hA, hJ, ⟨hj, hrev, hzero, hid⟩, _⟩ := h
  exact fixedAmbientReferenceEvaluation_of_mark refMark (numerator reference) (quadratic reference)
    refCoefficient refQuadratic refU refV printedPrimitiveDenominator
    (MarkedFullBasePlaneStabilityActionProofs.slitAmbient_numerator covering monodromy walks
      reference refPos)
    y hy hA hJ hj hzero hid hrev

/-- A common reference input on which both actual period operators are nonzero.
Source: G34 v1.5, §3.2, Definition 3.2 and Lemma 3.3 (checked against source);
the fixed ambient comparison supplies the two exact operator equations. -/
@[irreducible] public def FixedAmbientNonzeroReferencePair
    {T W : Type*} [AddCommGroup T] [AddCommGroup W]
    (mark : T ≃ₗ[ℤ] W) (a j : Module.End ℤ T) (U V : W →+ W) (N : ℕ) : Prop :=
  ∃ x : T,
    mark (a x) = N • mark x ∧ mark (j x) = U (mark x) - V (mark x) ∧
    a x ≠ 0 ∧ j x ≠ 0 ∧ j x ≠ x

public theorem fixedAmbientNonzeroReferencePair_iff
    {T W : Type*} [AddCommGroup T] [AddCommGroup W]
    (mark : T ≃ₗ[ℤ] W) (a j : Module.End ℤ T) (U V : W →+ W) (N : ℕ) :
    FixedAmbientNonzeroReferencePair mark a j U V N ↔
      ∃ x : T,
        mark (a x) = N • mark x ∧ mark (j x) = U (mark x) - V (mark x) ∧
        a x ≠ 0 ∧ j x ≠ 0 ∧ j x ≠ x := by
  delta FixedAmbientNonzeroReferencePair
  rfl

private theorem fixedAmbientNonzeroReferencePair_of_evaluation
    {T W : Type*} [AddCommGroup T] [AddCommGroup W] [Module.IsTorsionFree ℤ W]
    (mark : T ≃ₗ[ℤ] W) (a j : Module.End ℤ T) (A J U V : W →+ W) (N : ℕ)
    (hN : N ≠ 0) (h : FixedAmbientReferenceEvaluation mark a j A J U V N) :
    FixedAmbientNonzeroReferencePair mark a j U V N := by
  rw [fixedAmbientReferenceEvaluation_iff] at h
  rw [fixedAmbientNonzeroReferencePair_iff]
  obtain ⟨y, hy, ha, _, hj, _, hzero, hid, _⟩ := h
  let x := mark.symm y
  have hx : mark x = y := mark.apply_symm_apply y
  have hscale : N • y ≠ 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℤ]
    exact smul_ne_zero (Int.natCast_ne_zero.mpr hN) hy
  refine ⟨x, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx]
    exact ha
  · rw [hx]
    exact hj
  · intro hzero
    have hval := congrArg mark hzero
    rw [map_zero] at hval
    exact hscale (ha.symm.trans hval)
  · intro hz
    have hval := congrArg mark hz
    rw [map_zero] at hval
    exact hzero (hj.symm.trans hval)
  · intro he
    exact hid (hj.symm.trans ((congrArg mark he).trans hx))

set_option maxHeartbeats 400000 in
private theorem fixedAmbient_reference_of_operator_equations
    (a j : Module.End ℤ ((periods).fiber reference))
    (ha : ∀ x, refMark (a x) = refCoefficient (refMark x))
    (hj : ∀ x, refMark (j x) = refQuadratic (refMark x)) :
    FixedAmbientReferenceEvaluation refMark a j refCoefficient refQuadratic
      refU refV printedPrimitiveDenominator := by
  refine quadratic_reference_basis_evaluation.elim ?_
  intro y h
  obtain ⟨hy, hA, hJ, ⟨_, hrev, hzero, hid⟩, _⟩ := h
  have hx : refMark ((refMark).symm y) = y := (refMark).apply_symm_apply y
  have hval : refMark (j ((refMark).symm y)) = refU y - refV y :=
    (hj ((refMark).symm y)).trans ((congrArg refQuadratic hx).trans hJ)
  exact fixedAmbientReferenceEvaluation_of_mark refMark a j refCoefficient refQuadratic
    refU refV printedPrimitiveDenominator ha y hy hA hJ hval hzero hid hrev

set_option maxHeartbeats 400000 in
/-- Apply the fixed ambient theorem and evaluate its two operators on the same nonzero period.
Source: G34 v1.5, §3.2, Definition 3.2 and Lemma 3.3 (checked against source);
`markedPlumbing_actual_periodOperators_fixedAmbient` supplies both marking laws. -/
public theorem fixedAmbient_actual_application_nonzero_pair :
    ∃ a j : ∀ b, Module.End ℤ ((periods).fiber b),
      FixedAmbientNonzeroReferencePair refMark (a reference) (j reference)
        refU refV printedPrimitiveDenominator := by
  refine markedPlumbing_actual_periodOperators_fixedAmbient.elim ?_
  intro a ha
  refine ha.elim ?_
  intro j laws
  have vals := fixedAmbient_reference_of_operator_equations (a reference) (j reference)
    (laws.2.2.2.1 reference refPos) (laws.2.2.2.2 reference refPos)
  exact ⟨a, j, fixedAmbientNonzeroReferencePair_of_evaluation refMark (a reference) (j reference)
    refCoefficient refQuadratic refU refV printedPrimitiveDenominator
    printedPrimitiveDenominator_ne_zero vals⟩

#print axioms fixedAmbientNonzeroReferencePair_iff
#print axioms fixedAmbient_actual_application_nonzero_pair
#print axioms fixedAmbientReferenceEvaluation_iff
#print axioms fixedAmbient_actualAgreement_reference_evaluation

end PrintedFibreEvaluationChecks

#print axioms printed_saturated_quadratic_evaluation

set_option maxHeartbeats 400000 in
/-- Evaluate the named quadratic action on the selected reference basis vector,
excluding the reversed difference, zero and the identity.
Source: G34 v1.5, §3.2, Definition 3.2 and Lemma 3.3 (checked against source). -/
public theorem marked_t1_named_quadratic_reference_check :
    ∃ y : b3_periodLattice ℂ (refCover).C,
      refMark (quadratic reference ((refMark).symm y)) = refU y - refV y ∧
      refU y - refV y ≠ refV y - refU y ∧ refU y - refV y ≠ 0 ∧
      refU y - refV y ≠ y :=
  quadratic_reference_evaluation.imp (fun _ h ↦ h.1)

set_option maxHeartbeats 400000 in
/-- Evaluate both named commutation composites on the same reference basis
vector as a nonzero denominator multiple of the scalar difference.
Source: G34 v1.5, §3.2, Definition 3.2 and Lemma 3.3 (checked against source). -/
public theorem marked_t1_named_commute_reference_check :
    ∃ y : b3_periodLattice ℂ (refCover).C,
      let x := (refMark).symm y
      refMark (numerator reference (quadratic reference x)) =
        printedPrimitiveDenominator • (refU y - refV y) ∧
      refMark (quadratic reference (numerator reference x)) =
        printedPrimitiveDenominator • (refU y - refV y) ∧
      printedPrimitiveDenominator • (refU y - refV y) ≠ 0 :=
  quadratic_reference_evaluation.imp (fun _ h ↦ h.2)

#print axioms marked_t1_named_quadratic_reference_check
#print axioms marked_t1_named_commute_reference_check
#print axioms marked_t1_named_prym_lattice_check
#print axioms marked_t1_named_numerator_reference_check
#print axioms marked_t1_identity_reference_falsifier

end HodgeLean.Foundations.Program.G34Native
