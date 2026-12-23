module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianPointPush
public import HodgeLean.Foundations.Program.G34Native.MarkedCompactCommonWindow
public import HodgeLean.Foundations.Program.G34Native.MarkedPhiSlitTransport
public import HodgeLean.Foundations.Program.G34Native.BoundaryMonodromyCertificate
public import HodgeLean.Foundations.Program.G34Native.MarkedReferenceAppendixCells
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingCrossRatioWinding
import HodgeLean.Foundations.Program.ParabolicCohomologyLemmas
import HodgeLean.Foundations.Library.AlgebraicTopology.NonzeroWinding
import HodgeLean.Foundations.Program.G34Native.PeripheralBasedLoopMap
import HodgeLean.Foundations.Program.G34Native.MarkedCoverSlitPresentation
import HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianGeometry
import HodgeLean.Foundations.Program.G34Native.AppendixWordShapiro
import all HodgeLean.Foundations.Program.G34Native.AppendixBraidRetrace
import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseE2ReferenceInputs
import HodgeLean.Foundations.Program.G34Native.MarkedReferenceAppendixCellsProofs
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlitsChecks
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlitsProofs

public import HodgeLean.Foundations.Program.G34Native.MarkedPhiPoweredTransportSplitDefs
import HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianColumn
import all HodgeLean.Foundations.Program.G34Native.MarkedReferenceBraidReadoutWordsProofs

@[expose] public section

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open Topology HodgeLean.Foundations.Library.Hurwitz
open scoped UpperHalfPlane

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferenceBraidReadoutProofs

set_option maxHeartbeats 400000 in
/-- A cellular representative with the meridian parameters' local values has the class of the
`i`-th column of `1 - 6 N_j` in the printed basis: the class step of
`marked_reference_prym_braid_of_cellular_values`, which reads no coordinates. -/
theorem meridian_class_matrix (j : Fin 17)
    (p : (Fin 4 ⊕ Fin 4) → pc_Z printedParabolicTuple)
    (hvalues : ∀ i t, pc_c printedParabolicTuple (p i).val t =
      pc_c printedParabolicTuple (MarkedReferenceMeridianGeometry.meridianParameters j i) t)
    (i : Fin 4 ⊕ Fin 4) :
    printedParabolicBasis.equivFun (Submodule.Quotient.mk (p i)) =
      Matrix.mulVec (1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j)
        (Pi.basisFun ParabolicK (Fin 4 ⊕ Fin 4) i) := by
  obtain ⟨hinc, hcls⟩ := printed_interval_cycle_displacement j i
  have hm : MarkedReferenceMeridianGeometry.meridianParameters j i ∈
      pc_Z printedParabolicTuple :=
    (pc_Z printedParabolicTuple).sub_mem (printedParabolicParameters_mem i)
      ((pc_Z printedParabolicTuple).smul_mem _ hinc)
  have hloc : (p i).val - MarkedReferenceMeridianGeometry.meridianParameters j i ∈
      pc_localPart printedParabolicTuple := by
    refine Submodule.mem_pi.mpr fun t _ ↦ LinearMap.mem_ker.mpr ?_
    have hv := hvalues i t
    simp only [pc_c_unfold] at hv
    rw [Matrix.toLin'_apply, Pi.sub_apply, ← neg_sub (1 : Matrix (Fin 6) (Fin 6) ParabolicK),
      Matrix.neg_mulVec, Matrix.mulVec_sub, hv, sub_self, neg_zero]
  have hpm : (Submodule.Quotient.mk (p i) : pc_Vpar printedParabolicTuple) =
      Submodule.Quotient.mk ⟨MarkedReferenceMeridianGeometry.meridianParameters j i, hm⟩ :=
    (Submodule.Quotient.eq _).mpr (Submodule.mem_comap.mpr
      ((show pc_localPart printedParabolicTuple ≤ pc_trivialPart printedParabolicTuple from
        le_sup_right) hloc))
  have hsplit : (⟨MarkedReferenceMeridianGeometry.meridianParameters j i, hm⟩ :
      pc_Z printedParabolicTuple) =
      ⟨_, printedParabolicParameters_mem i⟩ -
        (markedRootPlumbingCenterOrder : ParabolicK) • ⟨_, hinc⟩ := rfl
  have hS : printedParabolicBasis.equivFun (Sum.elim (fun _ ↦ 0)
      (fun t ↦ ∑ k : Fin 4, g34b_X j k t • printedParabolicBasis (Sum.inl k)) i) =
      fun x ↦ g34b_N j x i := by
    funext x
    rcases i with a | a
    · rw [Sum.elim_inl, LinearEquiv.map_zero]
      rcases x with b | b <;> simp [g34b_N]
    · rw [Sum.elim_inr, Fin.sum_univ_four]
      simp only [LinearEquiv.map_add, LinearEquiv.map_smul]
      rcases x with b | b
      · fin_cases b <;> fin_cases a <;> simp [g34b_N]
      · simp [g34b_N]
  rw [hpm, hsplit, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, hcls,
    sub_eq_add_neg, ← neg_smul, LinearEquiv.map_add, LinearEquiv.map_smul, hS,
    Pi.basisFun_apply, Matrix.mulVec_single_one]
  change printedParabolicBasis.equivFun (printedParabolicCocycle i) + _ = _
  rw [← printedParabolicBasis_apply]
  funext x
  rw [Pi.add_apply, Pi.smul_apply, Module.Basis.equivFun_self, Matrix.col_apply]
  rw [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply]
  by_cases hix : i = x
  · rw [if_pos hix, if_pos hix.symm]
  · rw [if_neg hix, if_neg (Ne.symm hix)]

end HodgeLean.Foundations.Program.G34Native.MarkedReferenceBraidReadoutProofs

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferenceBraidReadout

open HodgeLean.Foundations.Program HodgeLean.Foundations.WeilHermitian
open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedReferencePrymEndpoint (boundaryAnchor comparison index MatchingMonodromy)
open MarkedReferenceMeridianGeometry (CompactLift atAnchor)
open MarkedReferenceAppendixCells (AppendixCells appendixBaseClasses)
open MarkedFullBaseGlobalSheet (centreCover centreInfinity referenceParameter)
open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses)
open MarkedFullBaseMeridianMotion (referenceMeridianEndpoint)

set_option quotPrecheck false in
local notation "Π" => FundamentalGroup (centreCover referenceParameter).puncturedBase
  (centreInfinity referenceParameter)
local notation "V" => Fin 6 → ParabolicK
local notation "I" => (Fin 4 ⊕ Fin 4)
local notation "Braid" => (FundamentalGroup _
  (marked_plumbing_configuration marked_plumbing_basepoint))
local notation "Data" => MarkedDiagonalIntegralData
  (markedRootPlumbingChart markedRootPlumbingExponent)
  (markedRootPlumbingSelector markedRootPlumbingExponent)
local notation "P" => (markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase)

set_option maxHeartbeats 400000 in
theorem marked_plumbing_appendix_braid_representation_aux :
    ∃ R : Braid →* Matrix I I ParabolicK, ∀ j : Fin 17,
      R (markedPhiPositiveBraid j ^ markedRootPlumbingExponent j)⁻¹ =
        1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j := by
  obtain ⟨w, hw⟩ := marked_plumbing_twist_winding_aux
  obtain ⟨S, hS⟩ : ∃ S : (Fin 17 → ℚ) → Matrix I I ParabolicK, ∀ a, S a =
      ∑ k, ((markedRootPlumbingCenterOrder : ParabolicK) /
        (markedRootPlumbingExponent k : ParabolicK) * (a k : ParabolicK)) • g34b_N k :=
    ⟨_, fun _ ↦ rfl⟩
  have hS0 : S 0 = 0 := by
    rw [hS]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Pi.zero_apply, Rat.cast_zero, mul_zero, zero_smul]
  have hSadd (a b : Fin 17 → ℚ) : S (a + b) = S a + S b := by
    rw [hS, hS, hS, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Pi.add_apply, Rat.cast_add, mul_add, add_smul]
  have hSS (a b : Fin 17 → ℚ) : S a * S b = 0 := by
    rw [hS, hS, Finset.sum_mul]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, g34b_h1 k l, smul_zero, smul_zero]
  refine ⟨{ toFun := fun g ↦ 1 + S (Multiplicative.toAdd (w g))
            map_one' := ?_
            map_mul' := fun g g' ↦ ?_ }, fun j ↦ ?_⟩
  · show 1 + S (Multiplicative.toAdd (w 1)) = 1
    rw [map_one, toAdd_one, hS0, add_zero]
  · show 1 + S (Multiplicative.toAdd (w (g * g'))) =
      (1 + S (Multiplicative.toAdd (w g))) * (1 + S (Multiplicative.toAdd (w g')))
    rw [map_mul, toAdd_mul, hSadd, add_mul, one_mul, mul_add, mul_one, hSS, add_zero]
    abel
  have hc : (markedRootPlumbingExponent j : ParabolicK) ≠ 0 :=
    Nat.cast_ne_zero.mpr ((by decide : ∀ k : Fin 17, markedRootPlumbingExponent k ≠ 0) j)
  show 1 + S (Multiplicative.toAdd
      (w (markedPhiPositiveBraid j ^ markedRootPlumbingExponent j)⁻¹)) = _
  rw [map_inv, map_pow, hw j, toAdd_inv, toAdd_pow, toAdd_ofAdd, hS,
    Finset.sum_eq_single j (fun k _ hk ↦ by
      rw [Pi.neg_apply, Pi.smul_apply, Pi.single_apply, if_neg hk, smul_zero, neg_zero,
        Rat.cast_zero, mul_zero, zero_smul])
      (fun hj ↦ (hj (Finset.mem_univ j)).elim),
    Pi.neg_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, Rat.cast_neg,
    Rat.cast_natCast, mul_neg, div_mul_cancel₀ _ hc]

set_option maxHeartbeats 400000 in
/-- The meridian column and injectivity of the based endpoint suffice for the
simultaneous coordinate and local cocycle readout.
Source: `point_push_cocycle_on_lasso` and `point_push_meridian_parameters`. -/
theorem reference_pullback_of_meridian_column
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (hP : IsCoveringMap (puncturedConfigurationMap (printedCommonWindowFamily hcover hmono)))
    (D : Data) (h : MatchingMonodromy D)
    (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
    (ρ : Π →* Multiplicative (AddAut V)) (u : I → Π → V)
    (hu : (∀ i a b, u i (a * b) = u i a + (ρ a).toAdd (u i b)) ∧
      (∀ t v, (ρ (poweredAppendixClasses t)).toAdd v = (printedParabolicTuple t).mulVec v) ∧
      (∀ i t, u i (poweredAppendixClasses t) =
        pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda i)) t))
    (j : Fin 17) (L : CompactLift (printedCommonWindowFamily hcover hmono) hP j) (i : I)
    (m : pc_Z printedParabolicTuple)
    (hm : m.val = MarkedReferenceMeridianGeometry.meridianParameters j i)
    (hinj : Function.Injective (referenceMeridianEndpoint j))
    (hcolumn :
      ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩).symm.trans
          ((A.coordinatesOf hv he ht).restrictScalars ℚ))
        (comparison D h
          ((MarkedReferencePrymMotion.transport (a := index D) (b := index D)
            (atAnchor D hr href L).val (atAnchor D hr href L).property)
          ((comparison D h).symm
          ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩)
          ((A.coordinatesOf hv he ht).symm (Pi.single i 1)))))) =
        printedParabolicBasis.equivFun (Submodule.Quotient.mk m)) :
    ∃ p : pc_Z printedParabolicTuple,
      ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩).symm.trans
          ((A.coordinatesOf hv he ht).restrictScalars ℚ))
        (comparison D h
          ((MarkedReferencePrymMotion.transport (a := index D) (b := index D)
            (atAnchor D hr href L).val (atAnchor D hr href L).property)
          ((comparison D h).symm
          ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩)
          ((A.coordinatesOf hv he ht).symm (Pi.single i 1)))))) =
        printedParabolicBasis.equivFun (Submodule.Quotient.mk p) ∧
      ∀ t (q : Π), referenceMeridianEndpoint j q = poweredAppendixClasses t →
        pc_c printedParabolicTuple p.val t = u i q := by
  refine ⟨m, hcolumn, fun t q hq ↦ ?_⟩
  obtain ⟨q', hq', hval⟩ := point_push_cocycle_on_lasso j t ρ (u i) (hu.1 i) _ rfl
  have hqq' : q = q' := hinj (hq.trans hq'.symm)
  rw [hm, hqq']
  exact (hval.trans (MarkedReferenceMeridianGeometry.point_push_meridian_parameters
    j i ρ (u i) (hu.1 i) hu.2.1 (hu.2.2 i) t)).symm

#print axioms reference_pullback_of_meridian_column

set_option maxHeartbeats 400000 in
theorem reference_transport_point_push_pullback_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (hP : IsCoveringMap (puncturedConfigurationMap (printedCommonWindowFamily hcover hmono)))
    (D : Data) (h : MatchingMonodromy D)
    (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
    (ρ : Π →* Multiplicative (AddAut V)) (u : I → Π → V)
    (hu : (∀ i a b, u i (a * b) = u i a + (ρ a).toAdd (u i b)) ∧
      (∀ t v, (ρ (poweredAppendixClasses t)).toAdd v = (printedParabolicTuple t).mulVec v) ∧
      (∀ i t, u i (poweredAppendixClasses t) =
        pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda i)) t))
    (j : Fin 17) (L : CompactLift (printedCommonWindowFamily hcover hmono) hP j) (i : I) :
    ∃ p : pc_Z printedParabolicTuple,
      ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩).symm.trans
          ((A.coordinatesOf hv he ht).restrictScalars ℚ))
        (comparison D h
          ((MarkedReferencePrymMotion.transport (a := index D) (b := index D)
            (atAnchor D hr href L).val (atAnchor D hr href L).property)
          ((comparison D h).symm
          ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩)
          ((A.coordinatesOf hv he ht).symm (Pi.single i 1)))))) =
        printedParabolicBasis.equivFun (Submodule.Quotient.mk p) ∧
      ∀ t (q : Π), referenceMeridianEndpoint j q = poweredAppendixClasses t →
        pc_c printedParabolicTuple p.val t = u i q := by
  obtain ⟨hinc, -⟩ := printed_interval_cycle_displacement j i
  let m : pc_Z printedParabolicTuple :=
    ⟨MarkedReferenceMeridianGeometry.meridianParameters j i,
      (pc_Z printedParabolicTuple).sub_mem (printedParabolicParameters_mem i)
        ((pc_Z printedParabolicTuple).smul_mem _ hinc)⟩
  exact reference_pullback_of_meridian_column hcover hmono hP D h hr href A hv he ht
    ρ u hu j L i m rfl
    (MarkedReferenceMeridianColumn.reference_meridian_endpoint_injective j)
    (MarkedReferenceMeridianColumn.reference_meridian_column hcover hmono hP D h hr href
      A hv he ht j L i m rfl)

set_option maxHeartbeats 400000 in
theorem marked_reference_point_push_readout_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (hP : IsCoveringMap (puncturedConfigurationMap (printedCommonWindowFamily hcover hmono)))
    (D : Data) (h : MatchingMonodromy D)
    (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
    (hpull : ∀ (ρ : Π →* Multiplicative (AddAut V)) (u : I → Π → V),
      ((∀ i a b, u i (a * b) = u i a + (ρ a).toAdd (u i b)) ∧
        (∀ t v, (ρ (poweredAppendixClasses t)).toAdd v = (printedParabolicTuple t).mulVec v) ∧
        (∀ i t, u i (poweredAppendixClasses t) =
          pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda i)) t)) →
      ∀ (j : Fin 17) (L : CompactLift (printedCommonWindowFamily hcover hmono) hP j) (i : I),
        ∃ p : pc_Z printedParabolicTuple,
          ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩).symm.trans
              ((A.coordinatesOf hv he ht).restrictScalars ℚ))
            (comparison D h
              ((MarkedReferencePrymMotion.transport (a := index D) (b := index D)
                (atAnchor D hr href L).val (atAnchor D hr href L).property)
              ((comparison D h).symm
              ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩)
              ((A.coordinatesOf hv he ht).symm (Pi.single i 1)))))) =
            printedParabolicBasis.equivFun (Submodule.Quotient.mk p) ∧
          ∀ t (q : Π), referenceMeridianEndpoint j q = poweredAppendixClasses t →
            pc_c printedParabolicTuple p.val t = u i q) :
    ∃ (ρ : Π →* Multiplicative (AddAut V)) (u : I → Π → V),
      ((∀ i a b, u i (a * b) = u i a + (ρ a).toAdd (u i b)) ∧
        (∀ t v, (ρ (poweredAppendixClasses t)).toAdd v = (printedParabolicTuple t).mulVec v) ∧
        (∀ i t, u i (poweredAppendixClasses t) =
          pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda i)) t)) ∧
      ∀ (j : Fin 17) (L : CompactLift (printedCommonWindowFamily hcover hmono) hP j),
        ∃ p : I → pc_Z printedParabolicTuple,
          (∀ i,
            ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩).symm.trans
              ((A.coordinatesOf hv he ht).restrictScalars ℚ))
              (comparison D h
              ((MarkedReferencePrymMotion.transport (a := index D) (b := index D)
                (atAnchor D hr href L).val (atAnchor D hr href L).property)
              ((comparison D h).symm
              ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩)
              ((A.coordinatesOf hv he ht).symm (Pi.single i 1)))))) =
              printedParabolicBasis.equivFun (Submodule.Quotient.mk (p i))) ∧
          ∀ i t (q : Π),
            referenceMeridianEndpoint j q = poweredAppendixClasses t →
            pc_c printedParabolicTuple (p i).val t = u i q := by
  obtain ⟨ρ, u, hu⟩ := marked_reference_appendix_cocycles_aux
  refine ⟨ρ, u, hu, fun j L ↦ ?_⟩
  choose p hp hq using hpull ρ u hu j L
  exact ⟨p, hp, hq⟩

set_option maxHeartbeats 400000 in
theorem marked_reference_braid_of_point_push_coordinates_aux
    (Q : WithJ (a := -3) (HQ (P).X 1) ⟨(P).W.J, (P).W.J_sq⟩ ≃ₗ[ParabolicK] (I → ParabolicK))
    (D : Data) (h : MatchingMonodromy D) (c : Fin 17 → ℕ) (rev : Bool)
    (R : Braid →* Matrix I I ParabolicK)
    (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (F : TopologicalCoverFamily centreCover)
    (hF : IsCoveringMap (puncturedConfigurationMap F))
    (hR : ∀ j : Fin 17,
      R ((markedPhiReferenceTorusBraid (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) c rev)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (boundary_loop (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) j))))⁻¹ =
        1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j)
    (ρ : Π →* Multiplicative (AddAut V)) (u : I → Π → V)
    (hu : (∀ i a b, u i (a * b) = u i a + (ρ a).toAdd (u i b)) ∧
      (∀ t v, (ρ (poweredAppendixClasses t)).toAdd v = (printedParabolicTuple t).mulVec v) ∧
      (∀ i t, u i (poweredAppendixClasses t) =
        pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda i)) t))
    (hpush : ∀ (j : Fin 17) (L : CompactLift F hF j),
      ∃ p : I → pc_Z printedParabolicTuple,
        (∀ i,
          ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩).symm.trans (Q.restrictScalars ℚ))
            (comparison D h
            ((MarkedReferencePrymMotion.transport (a := index D) (b := index D)
              (atAnchor D hr href L).val (atAnchor D hr href L).property)
            ((comparison D h).symm
            ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩) (Q.symm (Pi.single i 1)))))) =
            printedParabolicBasis.equivFun (Submodule.Quotient.mk (p i))) ∧
        ∀ i t (q : Π),
          referenceMeridianEndpoint j q = poweredAppendixClasses t →
          pc_c printedParabolicTuple (p i).val t = u i q) :
    ∀ (j : Fin 17) (L : CompactLift F hF j) y,
      ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩).symm.trans (Q.restrictScalars ℚ))
        (comparison D h
        ((MarkedReferencePrymMotion.transport (a := index D) (b := index D)
          (atAnchor D hr href L).val (atAnchor D hr href L).property) y)) =
        Matrix.toLin' (R ((markedPhiReferenceTorusBraid
          (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) c rev)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            (boundary_loop (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) j))))⁻¹)
          (((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩).symm.trans (Q.restrictScalars ℚ))
            (comparison D h y)) := by
  intro j L y
  obtain ⟨p, hp, hread⟩ := hpush j L
  have hvalues : ∀ i t, pc_c printedParabolicTuple (p i).val t =
      pc_c printedParabolicTuple (MarkedReferenceMeridianGeometry.meridianParameters j i) t := by
    intro i t
    obtain ⟨q, hq, huq⟩ := point_push_cocycle_on_lasso j t ρ (u i) (hu.1 i) _ rfl
    exact (hread i t q hq).trans (huq.trans
      (MarkedReferenceMeridianGeometry.point_push_meridian_parameters
        j i ρ (u i) (hu.1 i) hu.2.1 (hu.2.2 i) t))
  rw [hR j]
  let T := MarkedReferencePrymMotion.transport (a := index D) (b := index D)
    (atAnchor D hr href L).val (atAnchor D hr href L).property
  let cmp := comparison D h
  let M : Matrix I I ParabolicK :=
    1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j
  have hT : ∀ x, T ((markedPrintedGeometricPrymFamily.toPrymFamily.fiber (index D)).W.J x) =
      (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (index D)).W.J (T x) :=
    MarkedReferencePrymMotion.transport_quadratic _ _
  have hc : ∀ x, cmp ((markedPrintedGeometricPrymFamily.toPrymFamily.fiber (index D)).W.J x) =
      (P).W.J (cmp x) :=
    MarkedReferencePrymMotion.transport_quadratic _ _
  have hcs : ∀ z, cmp.symm ((P).W.J z) =
      (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (index D)).W.J (cmp.symm z) := by
    intro z
    apply cmp.injective
    rw [hc, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hclass : ∀ i, printedParabolicBasis.equivFun (Submodule.Quotient.mk (p i)) =
      Matrix.mulVec M (Pi.basisFun ParabolicK I i) :=
    MarkedReferenceBraidReadoutProofs.meridian_class_matrix j p hvalues
  have hκ : ∀ x, ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩).symm.trans (Q.restrictScalars ℚ)) x =
      Q ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩).symm x) := fun _ ↦ rfl
  have hG : ∀ x, ((cmp.symm.trans T).trans cmp).toLinearMap ((P).W.J x) =
      (P).W.J (((cmp.symm.trans T).trans cmp).toLinearMap x) := by
    intro x
    simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, hcs, hT, hc]
  have hy : ((cmp.symm.trans T).trans cmp).toLinearMap (cmp y) = cmp (T y) := by
    simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rw [Matrix.toLin'_apply, hκ, hκ, ← hy]
  refine MarkedReferenceMeridianPointPushProofs.coordinates_of_basis_values _ _ Q _ hG M
    (fun i ↦ ?_) (cmp y)
  have h' := hp i
  simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply] at h'
  refine Eq.trans ?_ (hclass i)
  simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, Pi.basisFun_apply]
  exact h'

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8192 in
theorem marked_reference_braid_of_point_push_aux
    (D : Data) (h : MatchingMonodromy D) (c : Fin 17 → ℕ) (rev : Bool)
    (R : Braid →* Matrix I I ParabolicK)
    (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (F : TopologicalCoverFamily centreCover)
    (hF : IsCoveringMap (puncturedConfigurationMap F))
    (hR : ∀ j : Fin 17,
      R ((markedPhiReferenceTorusBraid (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) c rev)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (boundary_loop (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) j))))⁻¹ =
        1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j)
    (ρ : Π →* Multiplicative (AddAut V)) (u : I → Π → V)
    (hu : (∀ i a b, u i (a * b) = u i a + (ρ a).toAdd (u i b)) ∧
      (∀ t v, (ρ (poweredAppendixClasses t)).toAdd v = (printedParabolicTuple t).mulVec v) ∧
      (∀ i t, u i (poweredAppendixClasses t) =
        pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda i)) t))
    (hpush : ∀ (j : Fin 17) (L : CompactLift F hF j),
      ∃ p : I → pc_Z printedParabolicTuple,
        (∀ i,
          markedReferencePrymRationalCoordinates (comparison D h
            ((MarkedReferencePrymMotion.transport (a := index D) (b := index D)
              (atAnchor D hr href L).val (atAnchor D hr href L).property)
            ((comparison D h).symm
            ((WithJ.equiv
            (⟨(markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase).W.J,
            (markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase).W.J_sq⟩
            : {T : Module.End ℚ
            (HQ (markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase).X 1)
            // T ∘ₗ T = (-3 : ℚ) • LinearMap.id})
            (markedPrymBasisCycle i)))))) =
            printedParabolicBasis.equivFun (Submodule.Quotient.mk (p i))) ∧
        ∀ i t (q : Π),
          referenceMeridianEndpoint j q = poweredAppendixClasses t →
          pc_c printedParabolicTuple (p i).val t = u i q) :
    ∀ (j : Fin 17) (L : CompactLift F hF j) y,
      markedReferencePrymRationalCoordinates (comparison D h
        ((MarkedReferencePrymMotion.transport (a := index D) (b := index D)
          (atAnchor D hr href L).val (atAnchor D hr href L).property) y)) =
        Matrix.toLin' (R ((markedPhiReferenceTorusBraid
          (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) c rev)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            (boundary_loop (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) j))))⁻¹)
          (markedReferencePrymRationalCoordinates (comparison D h y)) := by
  simp only [markedPrymBasisCycle, Pi.basisFun_apply] at hpush
  exact marked_reference_braid_of_point_push_coordinates_aux markedReferencePrymParabolicCoordinates
    D h c rev R hr href F hF hR ρ u hu hpush

/-- The Appendix A local values in the boundary-meridian form of the consumers: the
positive-turn form of `marked_plumbing_appendix_braid_representation` read along the
reference torus braid.
Source: `marked_phi_reference_torus_braid_meridian`. -/
theorem local_of_positive (D : Data) (R : Braid →* Matrix I I ParabolicK)
    (hR : ∀ j : Fin 17, R (markedPhiPositiveBraid j ^ markedRootPlumbingExponent j)⁻¹ =
      1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j) (j : Fin 17) :
    R ((markedPhiReferenceTorusBraid (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D)
      markedRootPlumbingExponent false)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (boundary_loop (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) j))))⁻¹ =
      1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j := by
  rw [marked_phi_reference_torus_braid_meridian]
  simpa only [Bool.false_eq_true, ↓reduceIte] using hR j

set_option maxHeartbeats 400000 in
theorem marked_reference_cocycle_pullback_braid_aux (D : Data)
    (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (hP : IsCoveringMap (puncturedConfigurationMap (printedCommonWindowFamily hcover hmono)))
    (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
    (hread : ∃ (ρ : Π →* Multiplicative (AddAut V)) (u : I → Π → V),
      ((∀ i a b, u i (a * b) = u i a + (ρ a).toAdd (u i b)) ∧
        (∀ t v, (ρ (poweredAppendixClasses t)).toAdd v = (printedParabolicTuple t).mulVec v) ∧
        (∀ i t, u i (poweredAppendixClasses t) =
          pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda i)) t)) ∧
      ∀ (j : Fin 17) (L : CompactLift (printedCommonWindowFamily hcover hmono) hP j),
        ∃ p : I → pc_Z printedParabolicTuple,
          (∀ i,
            ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩).symm.trans
              ((A.coordinatesOf hv he ht).restrictScalars ℚ))
              (comparison D (MarkedReferencePrymEndpoint.marked_reference_prym_based_match D)
              ((MarkedReferencePrymMotion.transport (a := index D) (b := index D)
                (atAnchor D hr href L).val (atAnchor D hr href L).property)
              ((comparison D (MarkedReferencePrymEndpoint.marked_reference_prym_based_match D)).symm
              ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩)
              ((A.coordinatesOf hv he ht).symm (Pi.single i 1)))))) =
              printedParabolicBasis.equivFun (Submodule.Quotient.mk (p i))) ∧
          ∀ i t (q : Π),
            referenceMeridianEndpoint j q = poweredAppendixClasses t →
            pc_c printedParabolicTuple (p i).val t = u i q) :
    ∃ R : Braid →* Matrix I I ParabolicK, ∀ (j : Fin 17)
        (E : CompactLift (printedCommonWindowFamily hcover hmono) hP j) y,
      ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩).symm.trans
          ((A.coordinatesOf hv he ht).restrictScalars ℚ))
        (comparison D (MarkedReferencePrymEndpoint.marked_reference_prym_based_match D)
        (MarkedReferencePrymMotion.transport (a := index D) (b := index D)
        (atAnchor D hr href E).val (atAnchor D hr href E).property y)) =
        Matrix.toLin' (R ((markedPhiReferenceTorusBraid
          (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) markedRootPlumbingExponent false)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            (boundary_loop (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) j))))⁻¹)
          (((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩).symm.trans
              ((A.coordinatesOf hv he ht).restrictScalars ℚ))
            (comparison D (MarkedReferencePrymEndpoint.marked_reference_prym_based_match D) y)) := by
  obtain ⟨R, hR⟩ := marked_plumbing_appendix_braid_representation_aux
  obtain ⟨ρ, u, hu, hpush⟩ := hread
  exact ⟨R, marked_reference_braid_of_point_push_coordinates_aux (A.coordinatesOf hv he ht) D
    (MarkedReferencePrymEndpoint.marked_reference_prym_based_match D)
    markedRootPlumbingExponent false R hr href (printedCommonWindowFamily hcover hmono) hP
    (local_of_positive D R hR) ρ u hu hpush⟩

set_option maxHeartbeats 400000 in
theorem marked_reference_cells_braid_local_values_aux (D : Data)
    (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (hP : IsCoveringMap (puncturedConfigurationMap (printedCommonWindowFamily hcover hmono)))
    (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
    (hread : ∃ (ρ : Π →* Multiplicative (AddAut V)) (u : I → Π → V),
      ((∀ i a b, u i (a * b) = u i a + (ρ a).toAdd (u i b)) ∧
        (∀ t v, (ρ (poweredAppendixClasses t)).toAdd v = (printedParabolicTuple t).mulVec v) ∧
        (∀ i t, u i (poweredAppendixClasses t) =
          pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda i)) t)) ∧
      ∀ (j : Fin 17) (L : CompactLift (printedCommonWindowFamily hcover hmono) hP j),
        ∃ p : I → pc_Z printedParabolicTuple,
          (∀ i,
            ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩).symm.trans
              ((A.coordinatesOf hv he ht).restrictScalars ℚ))
              (comparison D (MarkedReferencePrymEndpoint.marked_reference_prym_based_match D)
              ((MarkedReferencePrymMotion.transport (a := index D) (b := index D)
                (atAnchor D hr href L).val (atAnchor D hr href L).property)
              ((comparison D (MarkedReferencePrymEndpoint.marked_reference_prym_based_match D)).symm
              ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩)
              ((A.coordinatesOf hv he ht).symm (Pi.single i 1)))))) =
              printedParabolicBasis.equivFun (Submodule.Quotient.mk (p i))) ∧
          ∀ i t (q : Π),
            referenceMeridianEndpoint j q = poweredAppendixClasses t →
            pc_c printedParabolicTuple (p i).val t = u i q) :
    ∀ R : Braid →* Matrix I I ParabolicK,
      (∀ (j : Fin 17) (E : CompactLift (printedCommonWindowFamily hcover hmono) hP j) y,
        ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩).symm.trans
            ((A.coordinatesOf hv he ht).restrictScalars ℚ))
          (comparison D (MarkedReferencePrymEndpoint.marked_reference_prym_based_match D)
          (MarkedReferencePrymMotion.transport (a := index D) (b := index D)
          (atAnchor D hr href E).val (atAnchor D hr href E).property y)) =
          Matrix.toLin' (R ((markedPhiReferenceTorusBraid
            (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) markedRootPlumbingExponent false)
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
              (boundary_loop (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) j))))⁻¹)
            (((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩).symm.trans
                ((A.coordinatesOf hv he ht).restrictScalars ℚ))
              (comparison D (MarkedReferencePrymEndpoint.marked_reference_prym_based_match D) y))) →
      ∀ j : Fin 17, R ((markedPhiReferenceTorusBraid
          (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) markedRootPlumbingExponent false)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            (boundary_loop (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) j))))⁻¹ =
        1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j := by
  intro R hR j
  obtain ⟨E⟩ := MarkedReferenceMeridianGeometry.compact_lift_of_sweep
    (printedCommonWindowFamily hcover hmono) hP j
  obtain ⟨ρ, u, hu, hpush⟩ := hread
  obtain ⟨p, hp, hval⟩ := hpush j E
  have hvalues : ∀ i t, pc_c printedParabolicTuple (p i).val t =
      pc_c printedParabolicTuple (MarkedReferenceMeridianGeometry.meridianParameters j i) t := by
    intro i t
    obtain ⟨q, hq, huq⟩ := point_push_cocycle_on_lasso j t ρ (u i) (hu.1 i) _ rfl
    exact (hval i t q hq).trans (huq.trans
      (MarkedReferenceMeridianGeometry.point_push_meridian_parameters
        j i ρ (u i) (hu.1 i) hu.2.1 (hu.2.2 i) t))
  have hclass := MarkedReferenceBraidReadoutProofs.meridian_class_matrix j p hvalues
  refine Matrix.ext_of_mulVec_single fun i ↦ ?_
  have h1 := hR j E
    ((comparison D (MarkedReferencePrymEndpoint.marked_reference_prym_based_match D)).symm
      ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩) ((A.coordinatesOf hv he ht).symm (Pi.single i 1))))
  rw [hp i, hclass i, Pi.basisFun_apply] at h1
  simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, Matrix.toLin'_apply] at h1
  exact h1.symm

local notation "C₀" => markedPrintedCover printedCoverBase
local notation "T" => printedCoverParabolicTuple printedCoverBase

set_option maxHeartbeats 400000 in
theorem appendix_cells_slot_reading_aux
    (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
    (x : WithJ (HQ (P).X 1) ⟨(P).W.J, (P).W.J_sq⟩) (p : pc_Z printedParabolicTuple)
    (hp : A.coordinatesOf hv he ht x =
      printedParabolicBasis.equivFun (Submodule.Quotient.mk p))
    (ρ : Π →* Multiplicative (AddAut V)) (u : Π → V)
    (hu : (∀ a b, u (a * b) = u a + (ρ a).toAdd (u b)) ∧
      (∀ t v, (ρ (poweredAppendixClasses t)).toAdd v = (printedParabolicTuple t).mulVec v) ∧
      (∀ t, u (poweredAppendixClasses t) = pc_c printedParabolicTuple p.val t))
    (γ : Π) (hγ : ∀ v, (ρ γ).toAdd v = v)
    (β : Path MarkedReferenceAppendixCells.appendixBasepoint
      MarkedReferenceAppendixCells.appendixBasepoint)
    (hβ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β) =
      FundamentalGroup.map ⟨MarkedReferenceAppendixCells.referenceMove.symm,
        MarkedReferenceAppendixCells.referenceMove.symm.continuous⟩
        (centreInfinity referenceParameter) γ)
    (lift : Path (A.sheet : (markedPrintedCover printedCoverBase).puncturedSurface) A.sheet)
    (hlift : ∀ s, (markedPrintedCover printedCoverBase).puncturedMap (lift s) = β s)
    (loop : C(UnitAddCircle, (markedPrintedCover printedCoverBase).C))
    (hloop : ∀ s : unitInterval, loop ((s : ℝ) : UnitAddCircle) =
      ((lift s : (markedPrintedCover printedCoverBase).puncturedSurface) :
        (markedPrintedCover printedCoverBase).C))
    (z : hg2_H1 ℤ (markedPrintedCover printedCoverBase).root)
    (hz : hg8_H1map A.cells z =
      ((AlgebraicTopology.Singular.SingularChainComplex ℤ
        (TopCat.of (markedPrintedCover printedCoverBase).C)).sc 1).moduleCatHomologyClass
          (loopCycle ℤ loop)) :
    -printedRootFunctional (u γ) =
      (printedCurveFactor (markedPrintedCover printedCoverBase)).cellularKCharacters
        (markedPrintedCover printedCoverBase) A.cells hv he ht x z := by
  obtain ⟨w, hw⟩ := reference_word γ
  have hβw : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β) =
      AppendixClosedLiftWord.wordClass w := hβ.trans hw.symm
  let cov := (C₀).puncturedMap_isQuotientCoveringMap
  let m := cov.fundamentalGroupToMulOpposite A.sheet
  have hl : (C₀).puncturedMap ∘ lift.toContinuousMap = β := funext hlift
  have hfix : m (AppendixClosedLiftWord.wordClass w) = 1 := by
    rw [← hβw]
    exact cov.fundamentalGroupToMulOpposite_apply_mk_eq hl lift.source
      (lift.target.trans (one_smul PrintedReflectionGroup _).symm)
  let q : LinearMap.ker (hg2_bd1 ℤ (C₀).root) :=
    ⟨AppendixClosedLiftWord.edgeChain 1 w, LinearMap.mem_ker.mpr
      (AppendixClosedLiftWord.appendix_closed_word_boundary A w hfix)⟩
  have hsing := AppendixClosedLiftWord.appendix_closed_word_representative
    A w hfix β hβw lift hlift loop hloop q rfl
  have hcycle : z = Submodule.Quotient.mk q :=
    (attached_H1_comparison A.cells hv he ht).injective (hz.trans hsing.symm)
  rw [hcycle]
  let p' : pc_Z T := ⟨p.val, by simpa only [printedCoverParabolicTuple_base] using p.property⟩
  have hp' : parabolicTupleEqEquiv printedCoverParabolicTuple_base
      (Submodule.Quotient.mk p') = Submodule.Quotient.mk p :=
    tupleEquiv_mk printedCoverParabolicTuple_base p.val p'.property p.property
  have hshapiro := reference_word_shapiro A w γ hw hfix p p' rfl ρ u hu q rfl
  exact hshapiro.symm.trans
    (coordinate_word_character A hv he ht x p hp p' hp' (Submodule.Quotient.mk q))

#print axioms appendix_cells_slot_reading_aux

open MarkedPhiPoweredTransportSplit (rootData)
open MarkedReferencePrymMeridian (marking)
open MarkedReferencePrymMotion (factorMark transport)
open HodgeLean.Foundations.Library.Families.CompactChartContinuation
open scoped Matrix TensorProduct

local notation "Geo" => markedPrintedGeometricPrymFamily
local notation "C(" a ")" => (GeometricPrymFamily.cover Geo a)

set_option maxHeartbeats 400000 in
theorem assemble_printed_reference_aux
    (D : MarkedDiagonalIntegralData MarkedPrintedUnitSlit.chart MarkedPrintedUnitSlit.select)
    (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor (rootData D) = referenceParameter)
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (hP : IsCoveringMap (puncturedConfigurationMap (printedCommonWindowFamily hcover hmono)))
    (hlocalOf :
          let D := rootData D
          let hm := MarkedReferencePrymEndpoint.marked_reference_prym_based_match D
          let hr : D.radius = markedRootPlumbingRadius := hr
          let href := href
          let β := markedPhiReferenceTorusBraid (fun _ ↦ D.reference) markedRootPlumbingExponent false
          let loop := fun j : Fin 17 ↦ FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ D.reference) j))
          ∀ R : Braid →* Matrix I I ParabolicK,
            (∀ (j : Fin 17) (E : CompactLift (printedCommonWindowFamily hcover hmono) hP j) y,
              markedReferencePrymRationalCoordinates (comparison D hm (transport (a := index D) (b := index D)
                (atAnchor D hr href E).val (atAnchor D hr href E).property y)) =
                Matrix.toLin' (R (β (loop j))⁻¹) (markedReferencePrymRationalCoordinates (comparison D hm y))) →
            ∀ j, R (β (loop j))⁻¹ =
              1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j)
    (hlat :
          let D := rootData D
          let hr : D.radius = markedRootPlumbingRadius := hr
          let href := href
          let vhs := fun j : Fin 17 ↦ boundary_monodromy D.variation (fun _ ↦ D.reference) j
          let loop := fun j : Fin 17 ↦ FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ D.reference) j))
          ∃ (H : b2_LatticeLocalSystem (boundary_punctured 17))
            (m : H.fiber (boundaryAnchor D) ≃+
              (GeometricPrymFamily.factor Geo (index D)).lattice (C(index D)))
            (e : D.variation.L.fiber (boundaryAnchor D) ≃ₗ[ℚ] b2b_dual (H.fiber (boundaryAnchor D))),
            (∀ j x, e (vhs j x) =
              (b2b_dualLocalSystem H).transport (FundamentalGroup.toPath (loop j)) (e x)) ∧
            (∀ x l, CurveFactorData.h1 (C(index D)) (GeometricPrymFamily.factor Geo (index D))
              (D.compare (boundaryAnchor D) D.reference_pos x) (m l) = e x l) ∧
            ∀ (j : Fin 17) (E : CompactLift (printedCommonWindowFamily hcover hmono) hP j) l,
              factorMark (a := index D) (b := index D)
                (atAnchor D hr href E).val (atAnchor D hr href E).property (m l) =
              m ((H.transport (FundamentalGroup.toPath (loop j))).symm l))
    (hcomplex :
          let D := D
          let hm := MarkedReferencePrymEndpoint.marked_reference_prym_based_match (rootData D)
          let monodromy := fun j : Fin 17 ↦
            (boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap
          let E := (marked_diagonal_operator D).eigenspace (2 * hp_embed g34b_ω + 1)
          let N := fun j : Fin 17 ↦ Matrix.toLin'
            (g34b_Mlog hp_embed 1 (fun _ ↦ markedRootPlumbingCenterOrder) j)
          (∀ j x, marking (rootData D) hm
              (boundary_monodromy D.variation (fun _ ↦ D.reference) j x) = marking (rootData D) hm x +
              ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
                Matrix.toLin' (g34b_N j) (marking (rootData D) hm x)) →
            ∃ i : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] E, ∀ j,
              (monodromy j).baseChange ℂ ∘ₗ (E.subtype ∘ₗ i.toLinearMap) =
                (E.subtype ∘ₗ i.toLinearMap) ∘ₗ (1 - N j)) :
    let monodromy := fun j : Fin 17 ↦
      (boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap
    let E := (marked_diagonal_operator D).eigenspace (2 * hp_embed g34b_ω + 1)
    let N := fun j : Fin 17 ↦ Matrix.toLin'
      (g34b_Mlog hp_embed 1 (fun _ ↦ markedRootPlumbingCenterOrder) j)
    (∀ j, (monodromy j - 1) ^ 2 = 0) ∧
      ∃ i : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] E, ∀ j,
        (monodromy j).baseChange ℂ ∘ₗ (E.subtype ∘ₗ i.toLinearMap) =
          (E.subtype ∘ₗ i.toLinearMap) ∘ₗ (1 - N j) := by
  let A := markedReferenceAppendixCellFamily
  let ha := MarkedReferenceAppendixCells.appendix_cells_attachments A
  let hm := MarkedReferencePrymEndpoint.marked_reference_prym_based_match (rootData D)
  refine MarkedPhiPoweredTransportSplit.assemble D hr href
    (printedCommonWindowFamily hcover hmono) hP ?_ hlocalOf hlat hcomplex
  exact marked_reference_cocycle_pullback_braid_aux (rootData D) hr href hcover hmono hP
    A ha.1 ha.2.1 ha.2.2
    (marked_reference_point_push_readout_aux hcover hmono hP (rootData D) hm hr href
      A ha.1 ha.2.1 ha.2.2
      (reference_transport_point_push_pullback_aux hcover hmono hP (rootData D) hm hr href
        A ha.1 ha.2.1 ha.2.2))

#print axioms assemble_printed_reference_aux

end HodgeLean.Foundations.Program.G34Native.MarkedReferenceBraidReadout
