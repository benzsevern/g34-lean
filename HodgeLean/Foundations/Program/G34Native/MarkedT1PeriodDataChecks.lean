module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedT1PeriodData
public import HodgeLean.Foundations.Program.RelativeTorusAlg
public import HodgeLean.Foundations.Program.G34Native.MarkedT1NamedOperatorsChecks
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseSlitPeriodComparisonChecks
public import HodgeLean.Foundations.Program.G34Native.MarkedT1IntersectionEvaluationChecks
import HodgeLean.Foundations.Program.WeilPeriod.WeilMemberHodgeDimensions
import Mathlib.Tactic.NormNum

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

/-- Evaluate the complex period generator and integral pairing on the standard plane.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5, §3.2, Definition 3.2 for the restricted-polarization context (checked against source). -/
public theorem t1_standard_plane_period_and_intersection :
    b2a_stdVec ∈ b2_stdF ∧ b2a_pi b2a_stdVec 0 = 1 ∧
      b2_stdForm (Pi.single 0 1) (Pi.single 1 1) = 1 := by
  refine ⟨Submodule.mem_span_singleton_self _, ?_, ?_⟩
  · exact congrFun b2a_stdVec_pi 0
  · norm_num [b2a_stdForm_apply, Pi.single_apply]

/-- The zero filtration loses the displayed complex period.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5, §8.2 for the weight-one context (checked against source). -/
public theorem t1_standard_plane_zero_filtration_falsifier :
    (⊥ : Submodule ℂ _) ≠ b2_stdF := by
  intro hz
  have hm := t1_standard_plane_period_and_intersection.1
  rw [← hz] at hm
  have hx : b2a_stdVec = 0 := (Submodule.mem_bot ℂ).mp hm
  have hv := t1_standard_plane_period_and_intersection.2.1
  rw [hx, map_zero] at hv
  exact zero_ne_one hv

/-- The zero integral form loses the displayed intersection number.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5, §3.2, Definition 3.2 (checked against source). -/
public theorem t1_standard_plane_zero_form_falsifier :
    (0 : LinearMap.BilinForm ℤ (Fin 2 → ℤ)) ≠ b2_stdForm := by
  intro hz
  have hv := t1_standard_plane_period_and_intersection.2.2
  rw [← hz] at hv
  exact zero_ne_one hv

#print axioms t1_standard_plane_period_and_intersection
#print axioms t1_standard_plane_zero_filtration_falsifier
#print axioms t1_standard_plane_zero_form_falsifier

open MarkedPrintedUnitSlit (point select)
open MarkedFullBasePrymTransport (integralAssembly integralData inclusion)

local notation "covering" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "monodromy" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "walks" => (printedCommonWindow_hasWalks covering monodromy)
local notation "H₀" => (MarkedFullBasePrymTransport.periods covering monodromy walks)
local notation "F₀" => (MarkedFullBasePrymTransport.filtration covering monodromy walks)
local notation "Q₀" => (MarkedFullBasePrymTransport.form covering monodromy walks)
local notation "reference" => MarkedFullBaseGlobalSheet.referenceParameter

set_option maxHeartbeats 400000 in
/-- At the printed reference the restricted filtration and intersection form exclude both zero substitutions.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5, §3.2, Definition 3.2 and Lemma 3.5 (checked against source). -/
public theorem t1_reference_zero_data_falsifier
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H₀ F₀ Q₀) :
    F₀ reference ≠ ⊥ ∧ Q₀ reference ≠ 0 := by
  let k := select (point reference marked_root_plumbing_reference_pos)
  let family := markedPrintedGeometricPrymFamily.toPrymFamily
  let P := family.fiber k
  let m : (H₀).fiber reference ≃ₗ[ℤ] b2_abelianLattice P.X :=
    (MarkedFullBasePrymTransport.slitPrymMark covering monodromy walks
      reference marked_root_plumbing_reference_pos).toIntLinearEquiv
  letI := (torusCohomology_cupProductOf P.X).finite
  have hd : TopologicalSpace.dim P.X.left = 8 := (HodgeLean.Papers.g34h_fiber_polarized family k).dim_eq
  have hr : Module.finrank ℤ (b2_abelianLattice P.X) = 16 := by
    rw [← b2_two_mul_finrank (b2_abelianF P.X) (b2_abelianF_isWeightOne P.X),
      b2_abelian_finrank, hd]
  obtain ⟨y, hy⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (hr.symm ▸ (by decide : 0 < 16))
  let x := m.symm y
  have hx : x ≠ 0 := fun hz ↦ hy (m.symm.injective (hz.trans (map_zero m.symm).symm))
  have hF := h.hodge reference
  constructor
  · intro hz
    rw [hz] at hF
    have hc : b2_conjSubmodule ((H₀).fiber reference) ⊥ = ⊥ := by
      apply bot_unique
      intro v hv
      obtain ⟨u, hu, rfl⟩ := b2a_mem_conjSubmodule.mp hv
      simpa only [(Submodule.mem_bot ℂ).mp hu, map_zero] using
        (Submodule.zero_mem (⊥ : Submodule ℂ ((H₀).cFiber reference)))
    have htop := hF.sup_eq_top
    rw [hc, sup_bot_eq] at htop
    have hm : (1 : ℂ) ⊗ₜ[ℤ] x ∈ (⊤ : Submodule ℂ ((H₀).cFiber reference)) :=
      Submodule.mem_top
    rw [← htop] at hm
    have hz' : (1 : ℂ) ⊗ₜ[ℤ] x = 0 := (Submodule.mem_bot ℂ).mp hm
    exact hx (b2a_incl_injective (hz'.trans (TensorProduct.tmul_zero _ _).symm))
  · intro hz
    exact hx (b2_riemannForm_nondegenerate _ _ hF (h.polarized reference) x
      (fun z ↦ by simp only [hz, LinearMap.zero_apply]))

#print axioms t1_reference_zero_data_falsifier

set_option maxHeartbeats 400000 in
/-- Supply the printed polarization input with the canonical lattice assembly.
Source: G34 v1.5, §3.2, Definition 3.2 and Lemma 3.3 (checked against source). -/
public theorem t1_lattice_polarization_input
    (hhol : (MarkedPrintedBaseComparison.fullBasePeriods covering monodromy walks).IsHolomorphicSubbundle
      (Fin 17 → ℂ)
        (CommonPrymVariation.filtration MarkedPrintedBaseComparison.fullBaseIndex))
    (hcross : MarkedFullBaseIntersection.PreservesCrossingSigns covering monodromy walks) :
    b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H₀ F₀ Q₀ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := actual_t1_prym_lattice hhol hcross
  exact h

local notation "Prym" => markedPrintedGeometricPrymFamily.toPrymFamily
local notation "ambient" => (MarkedT1Ambient.actualSlitAmbientMark covering monodromy walks)

set_option maxHeartbeats 400000 in
/-- Supply the filtration argument of the printed integral-data constructor.
Source: G34 v1.5, §8.1, Lemmas 8.1–8.2 and Appendix A (checked against source). -/
public theorem t1_filtration_integral_data_check
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H₀ F₀ Q₀)
    (hQ : ∀ b hb x y,
      let k := select (point b hb)
      let compare := (integralAssembly covering monodromy walks h).choose b hb
      (b2b_vhs (Fin 17 → ℂ) H₀ F₀ Q₀ h).Q b x y =
        polarizationForm (torusCohomology_cupProductOf ((Prym).fiber k).X)
          ((Prym).nondegenerate k) (compare x) (compare y)) :
    ∃ D : MarkedDiagonalIntegralData MarkedPrintedUnitSlit.chart select,
      D.radius = markedRootPlumbingRadius := by
  obtain ⟨hF, _⟩ := actual_t1_slit_filtration h marked_root_transported_exponent_pos
  let data := integralData covering monodromy walks h hF hQ
  exact ⟨data.val, data.property⟩

set_option maxHeartbeats 400000 in
/-- Specialize the integral intersection identity to the reference saturation.
Source: G34 v1.5, §3.2, Definition 3.2 and Lemma 3.3 (checked against source). -/
public theorem t1_intersection_reference_check (x y : (H₀).fiber reference) :
    let hb := marked_root_plumbing_reference_pos
    let k := select (point reference hb)
    (markedPrintedGeometricPrymFamily.factor k).intersection
        (ambient reference hb (inclusion covering monodromy walks reference x))
        (ambient reference hb (inclusion covering monodromy walks reference y)) =
      Q₀ reference x y :=
  (actual_t1_slit_intersection_reference x y).symm

set_option maxHeartbeats 400000 in
/-- Evaluate an ordered pair on the actual saturation and check its signed reversal.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5, Appendix A for the printed family and §3.2, Definition 3.2 and Lemma 3.3 for the projector and polarization context (checked against source). The integral computation is `t1_ordered_intersection_reference_evaluation`. -/
public theorem t1_reference_ordered_intersection_check :
    let hb := marked_root_plumbing_reference_pos
    let k := select (point reference hb)
    MarkedT1IntersectionEvaluationChecks.SignedSaturatedIntersectionEvaluation
      (Q₀ reference) (markedPrintedGeometricPrymFamily.factor k).intersection
      ((ambient reference hb).toAddMonoidHom.comp (inclusion covering monodromy walks reference))
      (printedPrimitiveDenominator : ℤ) :=
  MarkedT1IntersectionEvaluationChecks.t1_ordered_intersection_reference_evaluation

set_option maxHeartbeats 400000 in
/-- Mapping the zero subspace fails the filtration equation at the actual reference fibre.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5, §9, Lemma 9.1 for the printed Hodge dimensions (checked against source). The dimension calculation uses `weil_member_hodge_dimensions`. -/
public theorem t1_reference_zero_filtration_falsifier
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H₀ F₀ Q₀) :
    let hb := marked_root_plumbing_reference_pos
    let k := select (point reference hb)
    let compare := (integralAssembly covering monodromy walks h).choose reference hb
    (⊥ : Submodule ℂ _).map (compare.toLinearMap.baseChange ℂ) ≠
      b60c_F ((Prym).fiber k) := by
  intro hb k compare hz
  rw [Submodule.map_bot] at hz
  let P := (Prym).fiber k
  let := (torusCohomology_cupProductOf P.X).finite
  have hr := (weil_member_hodge_dimensions P (HodgeLean.Papers.g34h_fiber_polarized Prym k)).1
  have hpos : 0 < Module.finrank ℂ (b60c_F P) := hr.symm ▸ (by decide : 0 < 2 * 4)
  have hzero : b60c_F P = ⊥ := hz.symm
  rw [hzero, finrank_bot] at hpos
  exact (Nat.lt_irrefl 0) hpos

#print axioms t1_reference_ordered_intersection_check
#print axioms t1_reference_zero_filtration_falsifier

/-- A positive half-period distinguishes the reference character from its sign reversal.
Source: G34 v1.5, §8.1, Lemmas 8.1–8.2 and Appendix A (checked against source).
The arithmetic uses the first coordinate in integral period coordinates. -/
public theorem t1_half_character_sign_falsifier :
    let x : ℤ → ℚ := fun l ↦ (1 / 2 : ℚ) * l
    x 1 = 1 / 2 ∧ x (-1) = -(1 / 2) ∧ x (-1) ≠ x 1 := by
  norm_num

set_option maxHeartbeats 400000 in
example
    (hhol : (MarkedPrintedBaseComparison.fullBasePeriods covering monodromy walks).IsHolomorphicSubbundle
      (Fin 17 → ℂ)
        (CommonPrymVariation.filtration MarkedPrintedBaseComparison.fullBaseIndex))
    (hcross : MarkedFullBaseIntersection.PreservesCrossingSigns covering monodromy walks) :
    F₀ reference ≠ ⊥ ∧ Q₀ reference ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := actual_t1_prym_lattice hhol hcross
  exact t1_reference_zero_data_falsifier h

section LatticeReference

local notation "L" => (MarkedPrintedBaseComparison.fullBasePeriods covering monodromy walks)
local notation "a" => (MarkedFullBasePrymTransport.numerator covering monodromy walks)
local notation "j" => (fun b ↦ AddMonoidHom.toIntLinearMap
  (b4_groupEnd ℂ (C := GaloisCurveCover.C (MarkedFullBaseGlobalSheet.centreCover b))
    (CurveFactorData.quadratic_coefficient
      (markedPrintedGeometricPrymFamily.factor (MarkedPrintedBaseComparison.fullBaseIndex b)))))
local notation "hb₀" => marked_root_plumbing_reference_pos
local notation "k₀" => (select (point reference hb₀))
local notation "D₀" => (markedPrintedGeometricPrymFamily.cover k₀)
local notation "M₀" => (MarkedFullBasePrymTransport.slitAmbientMark covering monodromy walks reference hb₀)
local notation "U₀" => (curvePeriodAction D₀ printedQuadraticScalar)
local notation "V₀" => (curvePeriodAction D₀ printedQuadraticScalar⁻¹)

private theorem evaluate_assembled_representative
    {X T Canonical P W : Type*}
    [AddCommGroup X] [AddCommGroup T] [AddCommGroup Canonical] [AddCommGroup P] [AddCommGroup W]
    (projector operator : Module.End ℤ T)
    (e : X ≃+ b63l_saturation (LinearMap.range projector)) (J : Module.End ℤ X)
    (identify : X ≃+ Canonical) (periods : X ≃+ P) (target : Canonical ≃+ P) (includePeriod : Canonical → T)
    (mark : T ≃ₗ[ℤ] W)
    (hJ : ∀ x, (e (J x)).val = operator (e x).val)
    (hI : ∀ x, includePeriod (identify x) = (e x).val)
    (hP : periods = identify.trans target)
    (z : b63l_saturation (LinearMap.range projector)) (hz : mark z.val ≠ 0) :
    ∃ x, e x = z ∧ includePeriod (identify x) = z.val ∧
      HEq (periods x) (target (identify x)) ∧ periods x ≠ 0 ∧
      mark (e (J x)).val = mark (operator z.val) := by
  let x := e.symm z
  have hx : e x = z := e.apply_symm_apply z
  have hx0 : x ≠ 0 := by
    intro h
    apply hz
    rw [← hx, h, map_zero]
    exact map_zero mark
  refine ⟨x, hx, (hI x).trans (congrArg Subtype.val hx), ?_, ?_, ?_⟩
  · exact heq_of_eq (DFunLike.congr_fun hP x)
  · intro h
    exact hx0 (periods.injective (h.trans (map_zero periods).symm))
  · rw [hJ x, hx]

/-- The inclusion, comparison and signed operator evaluated on one assembled period.
Source: G34 v1.5, §3.2, Definition 3.2 and Lemma 3.3 (checked against source). -/
@[irreducible] public def AssembledQuadraticEvaluation
    {T Canonical P W : Type} [AddCommGroup T] [AddCommGroup Canonical]
    [AddCommGroup P] [AddCommGroup W] (b : boundary_punctured 17)
    (projector : Module.End ℤ T) (includePeriod : Canonical → T)
    (target : Canonical ≃+ P) (mark : T ≃ₗ[ℤ] W) (U V : W →+ W) : Prop :=
  ∃ (H : b2_LatticeLocalSystem (boundary_punctured 17))
    (e : H.fiber b ≃+ b63l_saturation (LinearMap.range projector))
    (J : Module.End ℤ (H.fiber b)) (identify : H.fiber b ≃+ Canonical)
    (periods : H.fiber b ≃+ P)
    (z : b63l_saturation (LinearMap.range projector)) (x : H.fiber b),
      let y := mark z.val
      e x = z ∧ includePeriod (identify x) = z.val ∧ HEq (periods x) (target (identify x)) ∧
      periods x ≠ 0 ∧ mark (e (J x)).val = U y - V y ∧
      U y - V y ≠ V y - U y ∧ U y - V y ≠ 0 ∧ U y - V y ≠ y

public theorem assembledQuadraticEvaluation_iff
    {T Canonical P W : Type} [AddCommGroup T] [AddCommGroup Canonical]
    [AddCommGroup P] [AddCommGroup W] (b : boundary_punctured 17)
    (projector : Module.End ℤ T) (includePeriod : Canonical → T)
    (target : Canonical ≃+ P) (mark : T ≃ₗ[ℤ] W) (U V : W →+ W) :
    AssembledQuadraticEvaluation b projector includePeriod target mark U V ↔
      ∃ (H : b2_LatticeLocalSystem (boundary_punctured 17))
        (e : H.fiber b ≃+ b63l_saturation (LinearMap.range projector))
        (J : Module.End ℤ (H.fiber b)) (identify : H.fiber b ≃+ Canonical)
        (periods : H.fiber b ≃+ P)
        (z : b63l_saturation (LinearMap.range projector)) (x : H.fiber b),
          let y := mark z.val
          e x = z ∧ includePeriod (identify x) = z.val ∧ HEq (periods x) (target (identify x)) ∧
          periods x ≠ 0 ∧ mark (e (J x)).val = U y - V y ∧
          U y - V y ≠ V y - U y ∧ U y - V y ≠ 0 ∧ U y - V y ≠ y := by
  delta AssembledQuadraticEvaluation
  rfl

private theorem assembledQuadraticEvaluation_of_period
    {T Canonical P W : Type} [AddCommGroup T] [AddCommGroup Canonical]
    [AddCommGroup P] [AddCommGroup W] (b : boundary_punctured 17)
    (projector operator : Module.End ℤ T) (includePeriod : Canonical → T)
    (target : Canonical ≃+ P) (mark : T ≃ₗ[ℤ] W) (U V : W →+ W)
    (H : b2_LatticeLocalSystem (boundary_punctured 17))
    (e : H.fiber b ≃+ b63l_saturation (LinearMap.range projector))
    (J : Module.End ℤ (H.fiber b)) (identify : H.fiber b ≃+ Canonical)
    (periods : H.fiber b ≃+ P)
    (hJ : ∀ x, (e (J x)).val = operator (e x).val)
    (hI : ∀ x, includePeriod (identify x) = (e x).val)
    (hP : periods = identify.trans target)
    (h : ∃ z : b63l_saturation (LinearMap.range projector),
      let y := mark z.val
      y ≠ 0 ∧ mark (operator z.val) = U y - V y ∧
      U y - V y ≠ V y - U y ∧ U y - V y ≠ 0 ∧ U y - V y ≠ y) :
    AssembledQuadraticEvaluation b projector includePeriod target mark U V := by
  rw [assembledQuadraticEvaluation_iff]
  obtain ⟨z, hy, hq, hrev, hzero, hid⟩ := h
  obtain ⟨x, hx, hi, hp, hp0, hq'⟩ :=
    evaluate_assembled_representative projector operator e J identify periods target includePeriod
      mark hJ hI hP z hy
  exact ⟨H, e, J, identify, periods, z, x, hx, hi, hp, hp0, hq'.trans hq, hrev, hzero, hid⟩

set_option maxHeartbeats 400000 in
/-- Evaluate the assembled maps at the reference factor basis period.
Source: G34 v1.5, §3.2, Definition 3.2 and Lemma 3.3 (checked against source). -/
public theorem t1_assembled_reference_quadratic
    (hhol : (L).IsHolomorphicSubbundle (Fin 17 → ℂ)
      (CommonPrymVariation.filtration MarkedPrintedBaseComparison.fullBaseIndex))
    (hcross : MarkedFullBaseIntersection.PreservesCrossingSigns covering monodromy walks) :
    AssembledQuadraticEvaluation reference (a reference) (inclusion covering monodromy walks reference)
      (MarkedFullBasePrymTransport.slitPrymMark covering monodromy walks reference hb₀) M₀ U₀ V₀ := by
  refine (actual_t1_prym_lattice hhol hcross).elim ?_
  intro H hH
  refine hH.elim ?_
  intro e he
  refine he.elim ?_
  intro J hJ
  refine hJ.elim ?_
  intro identify hi
  refine hi.elim ?_
  intro periods laws
  exact assembledQuadraticEvaluation_of_period reference (a reference) (j reference)
    (inclusion covering monodromy walks reference)
    (MarkedFullBasePrymTransport.slitPrymMark covering monodromy walks reference hb₀) M₀ U₀ V₀
    H (e reference) (J reference) (identify reference) (periods reference hb₀)
    (laws.2.1 reference) (laws.2.2.2.1 reference) (laws.2.2.2.2.1 reference hb₀)
    printed_saturated_quadratic_evaluation

set_option maxHeartbeats 400000 in
/-- Evaluate the assembled lattice maps with the integrated marking on the actual reference fibre.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5, §3.2, Definition 3.2 and Lemma 3.3 for the projector and polarization context (checked against source). The integral calculation uses `t1_assembled_reference_quadratic` and `slitAmbientMark_eq_integrated`. -/
public theorem t1_assembled_integrated_reference_quadratic
    (hhol : (L).IsHolomorphicSubbundle (Fin 17 → ℂ)
      (CommonPrymVariation.filtration MarkedPrintedBaseComparison.fullBaseIndex))
    (hcross : MarkedFullBaseIntersection.PreservesCrossingSigns covering monodromy walks) :
    AssembledQuadraticEvaluation reference (a reference) (inclusion covering monodromy walks reference)
      (MarkedFullBasePrymTransport.slitPrymMark covering monodromy walks reference hb₀)
      (ambient reference hb₀) U₀ V₀ := by
  let evaluation := fun mark ↦
    AssembledQuadraticEvaluation reference (a reference) (inclusion covering monodromy walks reference)
      (MarkedFullBasePrymTransport.slitPrymMark covering monodromy walks reference hb₀) mark U₀ V₀
  have hmark := MarkedT1Ambient.slitAmbientMark_eq_integrated covering monodromy walks reference hb₀
  exact Eq.mp (congrArg evaluation hmark) (t1_assembled_reference_quadratic hhol hcross)

#print axioms t1_assembled_integrated_reference_quadratic
#print axioms assembledQuadraticEvaluation_iff
#print axioms t1_assembled_reference_quadratic

end LatticeReference

set_option maxHeartbeats 400000 in
/-- Evaluate the two retained comparisons on the same half of a basis character,
then reverse the plumbing period with the character held fixed.
Source: G34 v1.5, §8.1, Lemmas 8.1–8.2 and Appendix A (checked against source);
`printedPeriod` and `plumbingEval` give the exact period evaluation laws. -/
public theorem t1_integrated_reference_half_character
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H₀ F₀ Q₀) :
    MarkedFullBaseSlitPeriodComparison.IntegratedHalfCharacterEvaluation
      covering monodromy walks h marked_root_transported_exponent_pos reference
      marked_root_plumbing_reference_pos
      (fun l ↦ ambient reference marked_root_plumbing_reference_pos
        (inclusion covering monodromy walks reference l)) :=
  MarkedFullBaseSlitPeriodComparison.integratedHalfCharacter_evaluation
    covering monodromy walks h marked_root_transported_exponent_pos reference
    marked_root_plumbing_reference_pos _
    (fun l ↦ DFunLike.congr_fun
      (MarkedT1Ambient.slitAmbientMark_eq_integrated covering monodromy walks
        reference marked_root_plumbing_reference_pos) (inclusion covering monodromy walks reference l))

#print axioms t1_integrated_reference_half_character

#print axioms t1_half_character_sign_falsifier
#print axioms t1_lattice_polarization_input
#print axioms t1_filtration_integral_data_check
#print axioms t1_intersection_reference_check

end HodgeLean.Foundations.Program.G34Native
