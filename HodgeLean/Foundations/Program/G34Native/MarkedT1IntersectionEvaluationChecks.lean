module

public import HodgeLean.Foundations.Program.G34Native.MarkedT1PeriodData
import HodgeLean.Foundations.Program.G34Native.FactorProjectorAdjoint
import HodgeLean.Foundations.Library.IntegralHomology.StageTwo.Retractions

public section

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.MarkedT1IntersectionEvaluationChecks

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedPrintedBaseComparison (fullBaseIndex fullBasePeriods)
open MarkedPrintedUnitSlit (point select)
open MarkedFullBasePrymTransport (periods inclusion saturationMark numerator slitAmbientMark form)

private theorem unitPair_with_basis_period
    {T : Type} [AddCommGroup T] [Module.Free ℤ T] [Module.Finite ℤ T]
    (A : T →+ T) (N : ℕ) (Q : LinearMap.BilinForm ℤ T) (hsurj : Function.Surjective Q)
    (hrank : Module.finrank ℤ (projectorLattice A N) = 16) :
    ∃ w v : T, Q w v = 1 ∧ A v = N • v := by
  let f := A.toIntLinearMap - (N : ℤ) • (LinearMap.id : Module.End ℤ T)
  let B := Module.Free.chooseBasis ℤ T
  letI : Module.Free ℤ (LinearMap.range f) := Module.Free.of_basis
    (Submodule.basisOfPid B (LinearMap.range f)).2
  let S := projectorLattice A N
  letI : Module.Free ℤ S := Module.Free.of_basis (Submodule.basisOfPid B S).2
  letI : Module.Finite ℤ S := Module.Finite.of_injective S.subtype Subtype.val_injective
  obtain ⟨r, hr⟩ := HodgeLean.Foundations.IntegralHomology.StageTwo.kernel_retraction f
  let basis := Module.finBasisOfFinrankEq ℤ S hrank
  let v := basis 0
  let χ := (basis.coord 0).comp r
  obtain ⟨w, hw⟩ := hsurj χ
  have hv : χ v.val = 1 := by
    change basis.coord 0 (r v.val) = 1
    rw [hr v, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  exact ⟨w, v.val, (LinearMap.congr_fun hw v.val).trans hv,
    (mem_projectorLattice A N v.val).mp v.property⟩

/-- Both intersection forms evaluated on one ordered pair and on its signed reversal.
Source: G34 v1.5, §3.2, Definition 3.2 and Lemma 3.3, for the restricted form
(checked against source). The two evaluations use the adjoint equation for the
integral primitive numerator. -/
@[irreducible] def SignedSaturatedIntersectionEvaluation
    {L W : Type} [AddCommGroup L] [AddCommGroup W]
    (Q : LinearMap.BilinForm ℤ L) (R : LinearMap.BilinForm ℤ W)
    (mark : L →+ W) (n : ℤ) : Prop :=
  0 < n ∧ ∃ x y : L,
    Q x y = n ∧ R (mark x) (mark y) = n ∧
    Q (-x) y = -n ∧ R (mark (-x)) (mark y) = -n

theorem signedSaturatedIntersectionEvaluation_iff
    {L W : Type} [AddCommGroup L] [AddCommGroup W]
    (Q : LinearMap.BilinForm ℤ L) (R : LinearMap.BilinForm ℤ W)
    (mark : L →+ W) (n : ℤ) :
    SignedSaturatedIntersectionEvaluation Q R mark n ↔
      0 < n ∧ ∃ x y : L,
        Q x y = n ∧ R (mark x) (mark y) = n ∧
        Q (-x) y = -n ∧ R (mark (-x)) (mark y) = -n := by
  delta SignedSaturatedIntersectionEvaluation
  rfl

private theorem signedPair_of_projected_dual
    {L T W : Type} [AddCommGroup L] [AddCommGroup T] [AddCommGroup W]
    (A : Module.End ℤ T) (J : W →+ W) (N : ℕ) (hN : N ≠ 0)
    (S : L ≃+ b63l_saturation (LinearMap.range A)) (M : T ≃ₗ[ℤ] W) (mark : L →+ W)
    (Q₀ : LinearMap.BilinForm ℤ L) (Q : LinearMap.BilinForm ℤ T) (R : LinearMap.BilinForm ℤ W)
    (hmark : ∀ z, mark z = M (S z).val)
    (hsource : ∀ x y, Q₀ x y = Q (S x).val (S y).val)
    (hpair : ∀ x y, R (M x) (M y) = Q x y) (hproj : ∀ x, M (A x) = J (M x))
    (hQadj : ∀ x y, Q (A x) y = Q x (A y))
    (hRadj : ∀ x y, R (J x) y = R x (J y))
    (w v : T) (hunit : Q w v = 1) (hv : A v = N • v) :
    SignedSaturatedIntersectionEvaluation Q₀ R mark (N : ℤ) := by
  let wx : b63l_saturation (LinearMap.range A) :=
    ⟨A w, 1, one_ne_zero, w, (one_smul ℤ (A w)).symm⟩
  let vy : b63l_saturation (LinearMap.range A) :=
    ⟨v, (N : ℤ), Int.natCast_ne_zero.mpr hN, v, hv.trans (Nat.cast_smul_eq_nsmul ℤ N v).symm⟩
  let x := S.symm wx
  let y := S.symm vy
  have hx : (S x).val = A w := congrArg Subtype.val (S.apply_symm_apply wx)
  have hy : (S y).val = v := congrArg Subtype.val (S.apply_symm_apply vy)
  have hQ₀ : Q₀ x y = (N : ℤ) := by
    rw [hsource, hx, hy, hQadj, hv, map_nsmul, hunit]
    simp only [nsmul_eq_mul, mul_one]
  have htargetUnit : R (M w) (M v) = 1 := (hpair w v).trans hunit
  have htargetEig : J (M v) = N • M v := by
    rw [← hproj, hv, map_nsmul]
  have hR : R (mark x) (mark y) = (N : ℤ) := by
    rw [hmark, hmark, hx, hy, hproj, hRadj, htargetEig, map_nsmul, htargetUnit]
    simp only [nsmul_eq_mul, mul_one]
  rw [signedSaturatedIntersectionEvaluation_iff]
  refine ⟨Int.natCast_pos.mpr (Nat.pos_of_ne_zero hN), x, y, hQ₀, hR, ?_, ?_⟩
  · rw [map_neg, LinearMap.neg_apply, hQ₀]
  · rw [map_neg, map_neg, LinearMap.neg_apply, hR]

set_option maxHeartbeats 400000 in
private theorem markedFactor_adjoint (k : PrintedCoverIndex) :
    let D := markedPrintedGeometricPrymFamily.cover k
    let F := markedPrintedGeometricPrymFamily.factor k
    let A := b4_groupEnd ℂ (C := D.C) F.coefficient
    ∀ x y, F.intersection (A x) y = F.intersection x (A y) := by
  exact printedPrimitiveCoefficient_selfAdjoint (markedPrintedGeometricPrymFamily.cover k)
    (markedPrintedGeometricPrymFamily.factor k).intersection
    (markedPrintedGeometricPrymFamily.factor k).intersection_spec

set_option maxHeartbeats 400000 in
private theorem markedFactor_unit_pair (k : PrintedCoverIndex) :
    let D := markedPrintedGeometricPrymFamily.cover k
    let F := markedPrintedGeometricPrymFamily.factor k
    let A := b4_groupEnd ℂ (C := D.C) F.coefficient
    ∃ w v, F.intersection w v = 1 ∧ A v = printedPrimitiveDenominator • v := by
  intro D F A
  letI : Module.Finite ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_finite (Module.finrank_self ℂ)
  letI : Module.Free ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_free
  exact unitPair_with_basis_period A printedPrimitiveDenominator F.intersection
    (b3_intersectionForm_bijective (Module.finrank_self ℂ) F.intersection F.intersection_spec).2
    (markedPrintedGeometricPrymFamily.rank k)

set_option maxHeartbeats 400000 in
/-- Evaluate the restricted form and slit intersection on the same integral ordered pair.
Source: G34 v1.5, §3.2, Definition 3.2 and Lemma 3.3 (checked against source).
The exact integral comparison uses `fullBaseIntersectionSlit` for the ambient unit pair. -/
theorem t1_slit_saturated_intersection_evaluation
    (covering : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (monodromy : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily covering monodromy)))
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    SignedSaturatedIntersectionEvaluation (form covering monodromy walks b)
      (markedPrintedGeometricPrymFamily.factor (select (point b hb))).intersection
      ((MarkedT1Ambient.actualSlitAmbientMark covering monodromy walks b hb).toAddMonoidHom.comp
        (inclusion covering monodromy walks b))
      (printedPrimitiveDenominator : ℤ) := by
  let k := fullBaseIndex b
  let s := select (point b hb)
  let A := numerator covering monodromy walks b
  let S := saturationMark covering monodromy walks b
  let M := slitAmbientMark covering monodromy walks b hb
  let mark := (MarkedT1Ambient.actualSlitAmbientMark covering monodromy walks b hb).toAddMonoidHom.comp
    (inclusion covering monodromy walks b)
  have he := MarkedT1Ambient.slitAmbientMark_eq_integrated covering monodromy walks b hb
  have hmark z : mark z = M (S z).val := by
    change MarkedT1Ambient.actualSlitAmbientMark covering monodromy walks b hb (S z).val =
      M (S z).val
    exact DFunLike.congr_fun he.symm (S z).val
  refine (markedFactor_unit_pair k).elim ?_
  intro w hw
  refine hw.elim ?_
  intro v hv
  exact signedPair_of_projected_dual A
    (b4_groupEnd ℂ (C := (markedPrintedGeometricPrymFamily.cover s).C)
      (markedPrintedGeometricPrymFamily.factor s).coefficient)
    printedPrimitiveDenominator printedPrimitiveDenominator_ne_zero S M mark
    (form covering monodromy walks b) (CommonPrymVariation.form fullBaseIndex b)
    (markedPrintedGeometricPrymFamily.factor s).intersection hmark (fun _ _ ↦ rfl)
    (MarkedFullBaseIntersection.fullBaseIntersectionSlit covering monodromy walks b hb)
    (MarkedFullBasePlaneStabilityActionProofs.slitAmbient_numerator covering monodromy walks b hb)
    (markedFactor_adjoint k) (markedFactor_adjoint s) w v hv.1 hv.2

set_option maxHeartbeats 400000 in
/-- The ordered intersection at the printed reference equals the positive projector denominator.
Reversing its first period gives the negative of the same integer on both sides.
Source: G34 v1.5, §3.2, Definition 3.2 and Lemma 3.3 (checked against source). -/
theorem t1_ordered_intersection_reference_evaluation :
    let covering := MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
    let monodromy := MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
    let walks : HasWalks (compactDeck (printedCommonWindowFamily covering monodromy)) :=
      printedCommonWindow_hasWalks covering monodromy
    let b := MarkedFullBaseGlobalSheet.referenceParameter
    let hb := marked_root_plumbing_reference_pos
    SignedSaturatedIntersectionEvaluation (form covering monodromy walks b)
      (markedPrintedGeometricPrymFamily.factor (select (point b hb))).intersection
      ((MarkedT1Ambient.actualSlitAmbientMark covering monodromy walks b hb).toAddMonoidHom.comp
        (inclusion covering monodromy walks b))
      (printedPrimitiveDenominator : ℤ) :=
  t1_slit_saturated_intersection_evaluation
    MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
    MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
    (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
      MarkedCompactTotal.printed_fibre_monodromy_agreement_actual)
    MarkedFullBaseGlobalSheet.referenceParameter marked_root_plumbing_reference_pos

#print axioms signedSaturatedIntersectionEvaluation_iff
#print axioms t1_slit_saturated_intersection_evaluation
#print axioms t1_ordered_intersection_reference_evaluation

end HodgeLean.Foundations.Program.G34Native.MarkedT1IntersectionEvaluationChecks
