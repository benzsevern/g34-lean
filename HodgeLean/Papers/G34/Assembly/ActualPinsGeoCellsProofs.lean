module

public import HodgeLean.Papers.G34.Assembly.ActualPinsGeoCellsDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.HperiodBasePoint

@[expose] public section

/-!
# Pins at the geometric slit pin (unit G5a): proofs

One `_aux` body per law of the diagonal operator of a carried slit datum. The public wrappers are
in `ActualPinsGeoCells`.
-/

noncomputable section

open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G34Native
open HodgeLean.Foundations.Library.Hurwitz HodgeLean.Foundations.WeilHermitian
open scoped TensorProduct

namespace HodgeLean.Papers.G34.G34ActualPinsGeoCells

open G34ActualPinsGeo

local notation "Prym" => markedPrintedGeometricPrymFamily.toPrymFamily
local notation "Geo" => markedPrintedGeometricPrymFamily
set_option quotPrecheck false in
local notation "BasePrym" => (Prym).fiber printedCoverBase

/-- Conjugating a scalar-extended endomorphism by a composite comparison `e ∘ φ` is conjugating
by `e`, then by `φ ⊗ ℂ`.
Source: Mathlib `LinearMap.baseChange_tmul`, `LinearEquiv.baseChange_tmul`,
`LinearEquiv.baseChange_symm_tmul`. -/
theorem baseChange_conj_trans {M' M N : Type*} [AddCommGroup M'] [Module ℚ M'] [AddCommGroup M]
    [Module ℚ M] [AddCommGroup N] [Module ℚ N] (φ : M' ≃ₗ[ℚ] M) (e : M ≃ₗ[ℚ] N)
    (J : N →ₗ[ℚ] N) :
    (φ.trans e).symm.toLinearMap.baseChange ℂ ∘ₗ J.baseChange ℂ ∘ₗ
        (φ.trans e).toLinearMap.baseChange ℂ =
      (LinearEquiv.baseChange ℚ ℂ M' M φ).symm.toLinearMap ∘ₗ
        (e.symm.toLinearMap.baseChange ℂ ∘ₗ J.baseChange ℂ ∘ₗ e.toLinearMap.baseChange ℂ) ∘ₗ
        (LinearEquiv.baseChange ℚ ℂ M' M φ).toLinearMap := by
  refine LinearMap.ext fun z ↦ ?_
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a m =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_tmul,
      LinearEquiv.baseChange_tmul, LinearEquiv.baseChange_symm_tmul, LinearEquiv.trans_apply,
      LinearEquiv.symm_trans_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Body of `marked_diagonal_operator_dataTransfer`. -/
theorem marked_diagonal_operator_dataTransfer_aux {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex} (D : MarkedDiagonalIntegralData W s)
    {L' : d1_LocalSystem (boundary_punctured 17)} (Φ : L'.FlatIso D.variation.L) :
    marked_diagonal_operator (dataTransfer D Φ) =
      (diagonalFlatEquiv D Φ).symm.toLinearMap ∘ₗ marked_diagonal_operator D ∘ₗ
        (diagonalFlatEquiv D Φ).toLinearMap :=
  baseChange_conj_trans (Φ.equiv (boundary_cover 17 (fun _ ↦ D.reference)))
    (D.compare (boundary_cover 17 (fun _ ↦ D.reference)) D.reference_pos) _

/-- Body of `eigenspace_dataTransfer`. -/
theorem eigenspace_dataTransfer_aux {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex} (D : MarkedDiagonalIntegralData W s)
    {L' : d1_LocalSystem (boundary_punctured 17)} (Φ : L'.FlatIso D.variation.L) (μ : ℂ) :
    ((marked_diagonal_operator (dataTransfer D Φ)).eigenspace μ).map
        ((diagonalFlatEquiv D Φ : _ ≃ₗ[ℂ] _) : _ →ₗ[ℂ] _) =
      (marked_diagonal_operator D).eigenspace μ := by
  ext y
  rw [Submodule.mem_map_equiv, Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff,
    marked_diagonal_operator_dataTransfer_aux]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [← LinearEquiv.map_smul, (diagonalFlatEquiv D Φ).symm.injective.eq_iff]

/-! ### Moving the copied proof fields of an appendix pin along an index equation -/

set_option maxHeartbeats 400000 in
/-- The selected cover index of the carried root datum is that of `P` (radius and reference are
copied by `dataTransfer`).
Source: definitions of `pinTransfer`, `dataTransfer`, `MarkedReferencePrymEndpoint.index`. -/
theorem index_pinTransfer (P : G34SlitComparisonPin) {L' : d1_LocalSystem (boundary_punctured 17)}
    (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData P.data).variation.L) :
    MarkedReferencePrymEndpoint.index (MarkedPhiPoweredTransportSplit.rootData P.data) =
      MarkedReferencePrymEndpoint.index (MarkedPhiPoweredTransportSplit.rootData (pinTransfer P Φ).data) :=
  rfl

/-- Two casts of one deck-equivariant inverse from the reference centre cover are heterogeneously
equal, whatever the target covers.
Source: `HperiodBasePoint.inverseOnCover`; `Eq.rec`. -/
theorem inverseOnCover_heq {C₀ C C' : GaloisCurveCover PrintedReflectionGroup 20}
    (hc : C₀ = C) (hc' : C₀ = C') (e : C₀.C ≃ₜ C₀.C)
    (he : ∀ (g : PrintedReflectionGroup) x, e (g • x) = g • e x) :
    HEq (HperiodBasePoint.inverseOnCover hc e he) (HperiodBasePoint.inverseOnCover hc' e he) := by
  subst hc
  subst hc'
  rfl

set_option maxHeartbeats 400000 in
/-- The anchor readings of one compact lift at two plumbing data are heterogeneously equal: both
are the inverse lift moved from the reference centre cover.
Source: `HperiodBasePoint.atAnchor_eq_inverseOnCover`, `inverseOnCover_heq`. -/
theorem atAnchor_heq
    (D D' : MarkedDiagonalIntegralData (markedRootPlumbingChart markedRootPlumbingExponent)
      (markedRootPlumbingSelector markedRootPlumbingExponent))
    (hr : D.radius = markedRootPlumbingRadius)
    (href : MarkedReferencePrymEndpoint.boundaryAnchor D = MarkedFullBaseGlobalSheet.referenceParameter)
    (hr' : D'.radius = markedRootPlumbingRadius)
    (href' : MarkedReferencePrymEndpoint.boundaryAnchor D' = MarkedFullBaseGlobalSheet.referenceParameter)
    {F : TopologicalCoverFamily MarkedFullBaseGlobalSheet.centreCover}
    {hF : IsCoveringMap (puncturedConfigurationMap F)} {j : Fin 17}
    (E : MarkedReferenceMeridianGeometry.CompactLift F hF j) :
    HEq (MarkedReferenceMeridianGeometry.atAnchor D hr href E)
      (MarkedReferenceMeridianGeometry.atAnchor D' hr' href' E) :=
  (heq_of_eq (HperiodBasePoint.atAnchor_eq_inverseOnCover D hr href E)).trans
    ((inverseOnCover_heq _ _ _ _).trans
      (heq_of_eq (HperiodBasePoint.atAnchor_eq_inverseOnCover D' hr' href' E)).symm)

set_option maxHeartbeats 400000 in
/-- The endpoint law of an appendix pin, moved along an equation of cover indices.
Source: `G34PhiAppendixCellPin.endpointQuadratic` (G34 v1.5, §8.1, Appendix A); `Eq.rec`. -/
theorem endpointQuadratic_of_index_eq {k k' : PrintedCoverIndex} (h : k = k')
    (E : HQ ((Prym).fiber k).X 1 ≃ₗ[ℚ] HQ (BasePrym).X 1)
    (E' : HQ ((Prym).fiber k').X 1 ≃ₗ[ℚ] HQ (BasePrym).X 1) (hE : HEq E E')
    (hq : ∀ x, E (((Prym).fiber k).W.J x) = (BasePrym).W.J (E x)) :
    ∀ x, E' (((Prym).fiber k').W.J x) = (BasePrym).W.J (E' x) := by
  subst h
  cases hE
  exact hq

set_option maxHeartbeats 400000 in
/-- The compact-column law of an appendix pin, moved along an equation of cover indices.
Source: `G34PhiAppendixCellPin.compactColumns` (G34 v1.5, §8.1, Appendix A); `Eq.rec`. -/
theorem compactColumns_of_index_eq {k k' : PrintedCoverIndex} (h : k = k')
    (cells : MarkedReferenceAppendixCells.AppendixCells)
    (E : HQ ((Prym).fiber k).X 1 ≃ₗ[ℚ] HQ (BasePrym).X 1)
    (E' : HQ ((Prym).fiber k').X 1 ≃ₗ[ℚ] HQ (BasePrym).X 1) (hE : HEq E E')
    (A : {e : ((Geo).cover k).C ≃ₜ ((Geo).cover k).C //
      ∀ (g : PrintedReflectionGroup) x, e (g • x) = g • e x})
    (A' : {e : ((Geo).cover k').C ≃ₜ ((Geo).cover k').C //
      ∀ (g : PrintedReflectionGroup) x, e (g • x) = g • e x}) (hA : HEq A A')
    (m : ∀ e : ((Geo).cover k).C ≃ₜ ((Geo).cover k).C,
      (∀ (g : PrintedReflectionGroup) x, e (g • x) = g • e x) →
        ((Geo).factor k).lattice ((Geo).cover k) ≃+ ((Geo).factor k).lattice ((Geo).cover k))
    (m' : ∀ e : ((Geo).cover k').C ≃ₜ ((Geo).cover k').C,
      (∀ (g : PrintedReflectionGroup) x, e (g • x) = g • e x) →
        ((Geo).factor k').lattice ((Geo).cover k') ≃+ ((Geo).factor k').lattice ((Geo).cover k'))
    (hm : HEq m m') (j : Fin 17) (i : Fin 4 ⊕ Fin 4) :
    (let ha := MarkedReferenceAppendixCells.appendix_cells_attachments cells
      let Q := cells.coordinatesOf ha.1 ha.2.1 ha.2.2
      let action := WithJ.equiv ⟨(BasePrym).W.J, (BasePrym).W.J_sq⟩
      Q (action.symm (E
        (G34CurvePeriodMarkPin.characterTransport (m A.val A.property)
          (E.symm (action (Q.symm (Pi.basisFun ParabolicK (Fin 4 ⊕ Fin 4) i))))))) =
        (1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j).mulVec
          (Pi.basisFun ParabolicK (Fin 4 ⊕ Fin 4) i)) →
    (let ha := MarkedReferenceAppendixCells.appendix_cells_attachments cells
      let Q := cells.coordinatesOf ha.1 ha.2.1 ha.2.2
      let action := WithJ.equiv ⟨(BasePrym).W.J, (BasePrym).W.J_sq⟩
      Q (action.symm (E'
        (G34CurvePeriodMarkPin.characterTransport (m' A'.val A'.property)
          (E'.symm (action (Q.symm (Pi.basisFun ParabolicK (Fin 4 ⊕ Fin 4) i))))))) =
        (1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j).mulVec
          (Pi.basisFun ParabolicK (Fin 4 ⊕ Fin 4) i)) := by
  subst h
  cases hE
  cases hA
  cases hm
  exact id

end HodgeLean.Papers.G34.G34ActualPinsGeoCells
