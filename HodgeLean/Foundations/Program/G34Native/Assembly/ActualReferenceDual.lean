module

public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualPins
import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePlaneStabilityProofs
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseSlitPeriodComparisonProofs
import all HodgeLean.Foundations.Program.G34Native.Assembly.PeriodMap

/-! # D2: the reference dual of the chosen slit pin is the identity reading

The slit comparison chosen in `MarkedFullBasePrymTransport.integralAssembly` is characterized
by its evaluation law against `slitPrymMark` (`choose_spec.1`). The comparison
`MarkedActualRationalComparison.actualPeriodDualComparison`, built from `actualPeriodMark`,
satisfies the same law in the factor's character coordinates (`integralAssembly_h1_actualPeriodMark`,
from `MarkedFullBaseSlitPeriodComparison.printedPeriod`), and the
law determines the comparison because `CurveFactorData.h1` is an equivalence. So the two
comparisons are equal (`integralAssembly_choose_eq_actualPeriodDualComparison`). This relates
two objects through the named defining property; it does not unfold the existential.

At the chosen slit pin `G34ActualPins.slitComparison`, the datum's comparison is the assembly's
comparison by the conjunct of the existential the datum is chosen from
(`integralData_variation_compare`). That step holds because both sides come from the same
`choose`. Read through it, `D.compare ref` agrees with `actualPeriodDualComparison ref`
(`actual_compare_heq_actualPeriodDualComparison`), and the reference dual of the `hdual` binder
is the identity reading (`actual_reference_dual_of_heq`).

Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.G34ActualReferenceDual

open MarkedPrintedBaseComparison (fullBaseIndex fullBasePeriods)
open MarkedPrintedUnitSlit (point select)
open MarkedReferencePrymEndpoint (boundaryAnchor index)

local notation "hcoverActual" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "hmonoActual" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "walksActual" => printedCommonWindow_hasWalks hcoverActual hmonoActual

local notation "Cover" => markedPrintedGeometricPrymFamily.cover
local notation "Factor" => markedPrintedGeometricPrymFamily.factor
local notation "Family" => markedPrintedGeometricPrymFamily.toPrymFamily

local notation "ActualPeriods" =>
  MarkedFullBasePrymTransport.periods hcoverActual hmonoActual walksActual

set_option maxHeartbeats 400000 in
/-- The underlying vector of the saturated projector mark is the ambient image.
Source: `saturatedProjectorMarkOfAmbient`, `b65y_saturation_equiv` and `LinearEquiv.ofEq`. -/
theorem saturatedProjectorMarkOfAmbient_coe
    {M : Type*} [AddCommGroup M] {N : Type} [AddCommGroup N] [Module.IsTorsionFree ℤ N]
    (a : Module.End ℤ M) (p : N →+ N) (d : ℕ) (hd : d ≠ 0)
    (hp : ∀ y, p (p y) = d • p y)
    (ambient : M ≃ₗ[ℤ] N) (ha : ∀ x, ambient (a x) = p (ambient x))
    (l : b63l_saturation (LinearMap.range a)) :
    ((saturatedProjectorMarkOfAmbient a p d hd hp ambient ha l : projectorLattice p d) : N) =
      ambient (l : M) :=
  rfl

set_option maxHeartbeats 400000 in
/-- The underlying vector of a saturation mark followed by the saturated projector mark is the
ambient image.
Source: `saturatedProjectorMarkOfAmbient_coe` and `AddEquiv.trans_apply`. -/
theorem trans_saturatedProjectorMarkOfAmbient_coe {P : Type*} [AddCommGroup P]
    {M : Type*} [AddCommGroup M] {N : Type} [AddCommGroup N] [Module.IsTorsionFree ℤ N]
    (a : Module.End ℤ M) (p : N →+ N) (d : ℕ) (hd : d ≠ 0)
    (hp : ∀ y, p (p y) = d • p y)
    (ambient : M ≃ₗ[ℤ] N) (ha : ∀ x, ambient (a x) = p (ambient x))
    (sat : P ≃+ b63l_saturation (LinearMap.range a)) (l : P) :
    ((sat.trans (saturatedProjectorMarkOfAmbient a p d hd hp ambient ha).toAddEquiv l :
        projectorLattice p d) : N) = ambient (sat l : M) :=
  rfl

set_option maxHeartbeats 400000 in
/-- The inclusion of the saturated periods is the underlying vector of the saturation mark.
Source: the definition of `MarkedFullBasePrymTransport.inclusion`. -/
theorem inclusion_eq
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : MarkedCompactTotal.PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (MarkedCompactTotal.printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17) (l : (MarkedFullBasePrymTransport.periods hcover hmono walks).fiber b) :
    MarkedFullBasePrymTransport.inclusion hcover hmono walks b l =
      (MarkedFullBasePrymTransport.saturationMark hcover hmono walks b l :
        (fullBasePeriods hcover hmono walks).fiber b) :=
  rfl

set_option maxHeartbeats 400000 in
/-- The underlying vector of `actualPeriodMark` is the ambient image of the saturated period.
Source: the definition of `actualPeriodMark` and `saturatedProjectorMarkOfAmbient_coe`. -/
theorem actualPeriodMark_coe (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re)
    (l : (ActualPeriods).fiber b) :
    ((MarkedActualRationalComparison.actualPeriodMark b hb l :
        (Factor (select (point b hb))).lattice (Cover (select (point b hb)))) :
        b3_periodLattice ℂ (Cover (select (point b hb))).C) =
      MarkedFullBasePrymTransport.slitAmbientMark hcoverActual hmonoActual walksActual b hb
        (MarkedFullBasePrymTransport.saturationMark hcoverActual hmonoActual walksActual b l :
          (fullBasePeriods hcoverActual hmonoActual walksActual).fiber b) := by
  unfold MarkedActualRationalComparison.actualPeriodMark
  dsimp only
  exact trans_saturatedProjectorMarkOfAmbient_coe _ _ _ _ _ _ _ _ _

set_option maxHeartbeats 400000 in
/-- The characters of the comparison chosen in `integralAssembly` evaluate on `actualPeriodMark`
as the dual it compares. This is the evaluation law of the choice (`choose_spec.1`), read
through `slitPrymMark` in the factor's character coordinates.
Source: `MarkedFullBaseSlitPeriodComparison.printedPeriod` and `actualPeriodMark_coe`. -/
theorem integralAssembly_h1_actualPeriodMark
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) (ActualPeriods)
      (MarkedFullBasePrymTransport.filtration hcoverActual hmonoActual walksActual)
      (MarkedFullBasePrymTransport.form hcoverActual hmonoActual walksActual))
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re)
    (x : b2b_dual ((ActualPeriods).fiber b)) (l : (ActualPeriods).fiber b) :
    (Factor (select (point b hb))).h1 (Cover (select (point b hb)))
        ((MarkedFullBasePrymTransport.integralAssembly hcoverActual hmonoActual walksActual h).choose
          b hb x)
        (MarkedActualRationalComparison.actualPeriodMark b hb l) = x l := by
  have period := MarkedFullBaseSlitPeriodComparison.printedPeriod hcoverActual hmonoActual
    walksActual h b hb x l
  dsimp only at period
  obtain ⟨l', hl', hx⟩ := period
  have hinc := congrArg
    (DFunLike.coe (MarkedFullBasePrymTransport.slitAmbientMark hcoverActual hmonoActual walksActual b hb))
    (inclusion_eq hcoverActual hmonoActual walksActual b l)
  have hm : MarkedActualRationalComparison.actualPeriodMark b hb l = l' :=
    Subtype.ext ((actualPeriodMark_coe b hb l).trans (hl'.trans hinc).symm)
  subst hm
  exact hx

set_option maxHeartbeats 400000 in
/-- A rational comparison whose characters evaluate on a lattice mark as a given dual is the
inverse character map after precomposition with the inverse mark.
Source: `MarkedActualRationalComparison.precomposeMark` and `LinearEquiv.eq_symm_apply`. -/
theorem eq_of_eval {V : Type*} [AddCommGroup V] [Module ℚ V] {T S : Type} [AddCommGroup T]
    [AddCommGroup S] (e : V ≃ₗ[ℚ] (S →+ ℚ)) (mark : T ≃+ S) (x : b2b_dual T) (z : V)
    (hz : ∀ l, e z (mark l) = x l) :
    z = e.symm (MarkedActualRationalComparison.precomposeMark mark x) := by
  refine (LinearEquiv.eq_symm_apply e).mpr (AddMonoidHom.ext fun l' ↦ ?_)
  have hl := hz (mark.symm l')
  rw [AddEquiv.apply_symm_apply] at hl
  exact hl

set_option maxHeartbeats 400000 in
/-- `actualPeriodDualComparison` applied: the inverse character map after precomposition with
the inverse of `actualPeriodMark`.
Source: the definition of `actualPeriodDualComparison`. -/
theorem actualPeriodDualComparison_apply (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re)
    (x : b2b_dual ((ActualPeriods).fiber b)) :
    MarkedActualRationalComparison.actualPeriodDualComparison b hb x =
      ((Factor (select (point b hb))).h1 (Cover (select (point b hb)))).symm
        (MarkedActualRationalComparison.precomposeMark
          (MarkedActualRationalComparison.actualPeriodMark b hb) x) :=
  rfl

set_option maxHeartbeats 400000 in
/-- D2, assembly form: the comparison chosen in `integralAssembly` is
`actualPeriodDualComparison` on every positive parameter. The two are related through the
evaluation law of the choice (`choose_spec.1`, via `integralAssembly_h1_actualPeriodMark`);
`actualPeriodDualComparison` is built without that choice.
Source: G34 v1.5, §3.2 Lemma 3.3 and §8 Lemma 8.2 (checked against source), with
`integralAssembly_h1_actualPeriodMark` and `eq_of_eval`. -/
theorem integralAssembly_choose_eq_actualPeriodDualComparison
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) (ActualPeriods)
      (MarkedFullBasePrymTransport.filtration hcoverActual hmonoActual walksActual)
      (MarkedFullBasePrymTransport.form hcoverActual hmonoActual walksActual))
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    (MarkedFullBasePrymTransport.integralAssembly hcoverActual hmonoActual walksActual h).choose b hb =
      MarkedActualRationalComparison.actualPeriodDualComparison b hb := by
  refine LinearEquiv.ext fun x ↦ ?_
  exact (eq_of_eval ((Factor (select (point b hb))).h1 (Cover (select (point b hb))))
    (MarkedActualRationalComparison.actualPeriodMark b hb)
    x _ (integralAssembly_h1_actualPeriodMark h b hb x)).trans
      (actualPeriodDualComparison_apply b hb x).symm

set_option maxHeartbeats 400000 in
/-- Transfer agreement of comparisons through the defining equalities of a datum: if the datum
carries the variation `V'` and, heterogeneously, the comparison `C` at radius
`markedRootPlumbingRadius`, then its comparison agrees with `C` on heterogeneously equal inputs.
Source: `MarkedDiagonalIntegralData` (field substitution). -/
theorem compare_heq_of_eq
    (D' : MarkedDiagonalIntegralData MarkedPrintedUnitSlit.chart select)
    (V' : d1_PolarizedVHS (Fin 17 → ℂ) (boundary_punctured 17))
    (C : ∀ (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re),
      V'.L.fiber b ≃ₗ[ℚ] HQ ((Family).fiber (select (point b hb))).X 1)
    (hr : D'.radius = markedRootPlumbingRadius) (hv : D'.variation = V')
    (hc : HEq D'.compare C)
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re)
    (x : D'.variation.L.fiber b) (y : V'.L.fiber b) (hxy : HEq x y) :
    HEq (D'.compare b hb x) (C b hb y) := by
  subst hv
  obtain ⟨radius, radius_pos, chart_mem, variation, weight_one, effective, lattice, lattice_fg,
    lattice_span, lattice_flat, compare, compare_filtration, compare_polarization,
    compare_integral, reference, reference_pos⟩ := D'
  dsimp only [MarkedDiagonalIntegralData.radius] at hr
  subst hr
  obtain rfl := eq_of_heq hc
  obtain rfl := eq_of_heq hxy
  exact HEq.rfl

local notation "unitData" => G34ActualPins.slitComparison.data
local notation "rootSlit" =>
  MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data
local notation "PrymVHS" => b2b_vhs (Fin 17 → ℂ) (ActualPeriods)
  (MarkedFullBasePrymTransport.filtration hcoverActual hmonoActual walksActual)
  (MarkedFullBasePrymTransport.form hcoverActual hmonoActual walksActual) actual_t1_polarized_family

set_option maxHeartbeats 400000 in
/-- At the chosen slit pin the datum carries the Prym period VHS and the assembly's comparison.
Both conjuncts hold because the datum is chosen from the existential that states them.
Source: `MarkedFullBasePlaneStability.integralData_variation_compare` at
`actual_t1_polarized_family`. -/
theorem actual_variation_compare :
    (unitData).variation = PrymVHS ∧
      HEq (unitData).compare
        (MarkedFullBasePrymTransport.integralAssembly hcoverActual hmonoActual walksActual
          actual_t1_polarized_family).choose :=
  MarkedFullBasePlaneStability.integralData_variation_compare hcoverActual hmonoActual walksActual
    actual_t1_polarized_family (actual_t1_integralData_hF actual_t1_polarized_family)
    actual_t1_integralData_hQ_actual

set_option maxHeartbeats 400000 in
/-- D2: at the chosen slit pin, `D.compare` (the comparison chosen in `integralAssembly`, read
against `slitPrymMark`) agrees with `actualPeriodDualComparison` on every positive parameter,
in particular on the reference fibre, on heterogeneously equal inputs.
Source: G34 v1.5, §3.2 Lemma 3.3 and §8 Lemma 8.2 (checked against source), with
`compare_heq_of_eq`, `actual_variation_compare` and
`integralAssembly_choose_eq_actualPeriodDualComparison`. -/
theorem actual_compare_heq_actualPeriodDualComparison
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re)
    (x : (rootSlit).variation.L.fiber b) (y : (PrymVHS).L.fiber b) (hxy : HEq x y) :
    HEq ((rootSlit).compare b hb x)
      (MarkedActualRationalComparison.actualPeriodDualComparison b hb y) := by
  have h := compare_heq_of_eq (unitData) (PrymVHS)
    (MarkedFullBasePrymTransport.integralAssembly hcoverActual hmonoActual walksActual
      actual_t1_polarized_family).choose
    G34ActualPins.slitComparison.radius_eq actual_variation_compare.1 actual_variation_compare.2
    b hb x y hxy
  rw [integralAssembly_choose_eq_actualPeriodDualComparison] at h
  exact h

set_option maxHeartbeats 400000 in
/-- The reference lattice mark of any slit pin is `actualPeriodMark` at the reference, read
along the selector index.
Source: the definition of `g34_phi_actual_reference_lattice_mark` and `eqRec_heq`. -/
theorem reference_lattice_mark_heq (slitPin : G34SlitComparisonPin) :
    HEq (g34_phi_actual_reference_lattice_mark slitPin)
      (MarkedActualRationalComparison.actualPeriodMark
        (boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData slitPin.data))
        (MarkedPhiPoweredTransportSplit.rootData slitPin.data).reference_pos) := by
  unfold g34_phi_actual_reference_lattice_mark
  exact (eqRec_heq_iff ..).mpr HEq.rfl

set_option maxHeartbeats 400000 in
/-- Reading the inverse character map along an index equality: equal marks and equal
cohomology classes, heterogeneously, give the same dual.
Source: `MarkedActualRationalComparison.precomposeMark` and `CurveFactorData.h1`. -/
theorem precompose_h1_heq {T : Type} [AddCommGroup T] {k k' : PrintedCoverIndex} (hk : k = k')
    (m : T ≃+ (Factor k).lattice (Cover k)) (m' : T ≃+ (Factor k').lattice (Cover k'))
    (hm : HEq m m') (z : HQ ((Factor k).fiber (Cover k)).X 1)
    (z' : HQ ((Factor k').fiber (Cover k')).X 1) (hz : HEq z z') :
    (MarkedActualRationalComparison.precomposeMark m).symm ((Factor k).h1 (Cover k) z) =
      (MarkedActualRationalComparison.precomposeMark m').symm ((Factor k').h1 (Cover k') z') := by
  cases hk
  cases hm
  cases hz
  rfl

set_option maxHeartbeats 400000 in
/-- D2, consumer form: at the chosen slit pin, the reference dual of the `hdual` binder of
`g34_actual_theoremA_of_premises` is the identity reading: it sends each fibre vector to the
heterogeneously equal vector of the Prym period dual.
Source: G34 v1.5, §3.2 Lemma 3.3 and §8 Lemma 8.2 (checked against source), with
`actual_compare_heq_actualPeriodDualComparison`, `reference_lattice_mark_heq` and
`precompose_h1_heq`. -/
theorem actual_reference_dual_of_heq
    (x : (rootSlit).variation.L.fiber (boundaryAnchor (rootSlit)))
    (y : b2b_dual ((ActualPeriods).fiber (boundaryAnchor (rootSlit)))) (hxy : HEq x y) :
    g34_phi_actual_reference_dual G34ActualPins.slitComparison x = y := by
  have hindex : index (rootSlit) = select (point (boundaryAnchor (rootSlit)) (rootSlit).reference_pos) := by
    apply congrArg (markedRootPlumbingSelector markedRootPlumbingExponent)
    apply Subtype.ext
    exact congrArg (fun r : ℝ ↦ fun j ↦ (r : ℂ) * (boundaryAnchor (rootSlit)).val j)
      G34ActualPins.slitComparison.radius_eq
  have hz := (actual_compare_heq_actualPeriodDualComparison (boundaryAnchor (rootSlit))
    (rootSlit).reference_pos x y hxy).trans
      (heq_of_eq (actualPeriodDualComparison_apply (boundaryAnchor (rootSlit))
        (rootSlit).reference_pos y))
  have he := precompose_h1_heq hindex (g34_phi_actual_reference_lattice_mark G34ActualPins.slitComparison)
    (MarkedActualRationalComparison.actualPeriodMark (boundaryAnchor (rootSlit))
      (rootSlit).reference_pos)
    (reference_lattice_mark_heq G34ActualPins.slitComparison) _ _ hz
  refine he.trans ?_
  exact (congrArg _ (LinearEquiv.apply_symm_apply _ _)).trans (LinearEquiv.symm_apply_apply _ _)

#print axioms saturatedProjectorMarkOfAmbient_coe
#print axioms trans_saturatedProjectorMarkOfAmbient_coe
#print axioms inclusion_eq
#print axioms actualPeriodMark_coe
#print axioms actualPeriodDualComparison_apply
#print axioms integralAssembly_h1_actualPeriodMark
#print axioms eq_of_eval
#print axioms integralAssembly_choose_eq_actualPeriodDualComparison
#print axioms compare_heq_of_eq
#print axioms actual_variation_compare
#print axioms actual_compare_heq_actualPeriodDualComparison
#print axioms reference_lattice_mark_heq
#print axioms precompose_h1_heq
#print axioms actual_reference_dual_of_heq

end HodgeLean.Foundations.Program.G34Native.G34ActualReferenceDual
