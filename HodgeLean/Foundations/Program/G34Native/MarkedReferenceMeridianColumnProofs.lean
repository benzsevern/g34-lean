module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferenceBraidReadoutWords
public import HodgeLean.Foundations.Program.G34Native.MarkedReferenceAppendixCellsProofs

import HodgeLean.Foundations.Program.G34Native.MarkedReferenceFactorMark
import HodgeLean.Foundations.Program.G34Native.AppendixClosedLiftWordSpan
import all HodgeLean.Foundations.Program.G34Native.MarkedReferenceBraidReadoutWordsProofs
import all HodgeLean.Foundations.Program.G34Native.AppendixBraidRetrace
import all HodgeLean.Foundations.Program.G34Native.SaturatedCharacters
import all HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianGeometryDefs
import all HodgeLean.Foundations.Program.G34Native.PrintedParabolicCocycles
import all HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianPointPushProofs
import HodgeLean.Foundations.Program.G34Native.MarkedReferenceAppendixCellsLassos
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseE3AssemblyDefs
import HodgeLean.Foundations.Program.ComponentTransportNormalizedPathWord
import all HodgeLean.Foundations.Program.G34Native.MarkedCompactTotalCovering
import all HodgeLean.Foundations.Program.G34Native.MarkedCompactFibrePatchProofs
import all HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreLocalGraphProofs
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianMotionChecks

/-! Implication from the actual compact meridian lift and explicit Appendix cells
to the signed coordinate column required by the reference braid readout.
Scope is the based reference fibre at the standard radius. -/

@[expose] public section

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open Topology HodgeLean.Foundations.Library.Hurwitz
open CategoryTheory AlgebraicTopology.Singular
open scoped UpperHalfPlane

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianColumnProofs

open HodgeLean.Foundations.Program HodgeLean.Foundations.WeilHermitian
open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedReferencePrymEndpoint (boundaryAnchor comparison index MatchingMonodromy endpointLift)
open MarkedReferenceMeridianGeometry (CompactLift atAnchor)
open MarkedReferenceAppendixCells (AppendixCells appendixBasepoint referenceMove referenceClassEquiv)
open MarkedFullBaseGlobalSheet (centreCover centreInfinity referenceParameter)
open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses)
open MarkedFullBaseMeridianMotion (referenceMeridianEndpoint)

set_option quotPrecheck false in
local notation "Π" => FundamentalGroup (centreCover referenceParameter).puncturedBase
  (centreInfinity referenceParameter)
local notation "I" => (Fin 4 ⊕ Fin 4)
local notation "Data" => MarkedDiagonalIntegralData
  (markedRootPlumbingChart markedRootPlumbingExponent)
  (markedRootPlumbingSelector markedRootPlumbingExponent)
local notation "P" => (markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase)

local notation "C₀" => markedPrintedCover printedCoverBase
local notation "Cref" => centreCover referenceParameter
local notation "Geo" => markedPrintedGeometricPrymFamily

set_option maxHeartbeats 400000 in
theorem reference_meridian_endpoint_injective_aux (j : Fin 17) :
    Function.Injective (referenceMeridianEndpoint j) := by
  let c := MarkedFullBaseMeridianMotion.centre j
  let r := MarkedFullBaseMeridianMotion.radii j
  let b := MarkedFullBaseTransportedSlits.horizontalReferenceMeridian j
  have hfix (t : Fin 20) :
      MarkedFullBaseMeridianMotion.supportedMotion c r (markedRootPlumbingExponent j) 1
          (MarkedFullBaseChart.position referenceParameter t : OnePoint ℂ) =
        (MarkedFullBaseChart.position referenceParameter t : OnePoint ℂ) :=
    (MarkedFullBaseMeridianMotion.track j 1 t).trans
      (congrArg (fun v ↦ (MarkedFullBaseChart.position v t : OnePoint ℂ)) b.target)
  exact MarkedReferenceFactorMark.supported_endpoint_injective c r
    (markedRootPlumbingExponent j) hfix

private theorem punctured_mem_iff_of_base_move
    (C B : GaloisCurveCover PrintedReflectionGroup 20)
    (K : C.C ≃ₜ B.C) (m : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (b : C.puncturedBase ≃ₜ B.puncturedBase)
    (hb : ∀ x, (b x).val = m x.val)
    (hK : ∀ x, B.map (K x) = m (C.map x)) (x : C.C) :
    x ∈ C.puncturedSurface ↔ K x ∈ B.puncturedSurface := by
  change C.map x ∈ C.puncturedBase ↔ B.map (K x) ∈ B.puncturedBase
  rw [hK]
  constructor
  · intro hx
    rw [← hb ⟨C.map x, hx⟩]
    exact (b ⟨C.map x, hx⟩).property
  · intro hx
    let y : B.puncturedBase := ⟨m (C.map x), hx⟩
    have hy : (b.symm y).val = C.map x :=
      m.injective ((hb (b.symm y)).symm.trans (congrArg Subtype.val (b.apply_symm_apply y)))
    rw [← hy]
    exact (b.symm y).property

private theorem transport_endpoint_projection
    {C B B' : GaloisCurveCover PrintedReflectionGroup 20} (hc : B = B')
    (K : C.C ≃ₜ B'.C) (b : C.puncturedBase ≃ₜ B'.puncturedBase)
    (m : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hb : ∀ x, (b x).val = m x.val)
    (hK : ∀ x, B'.map (K x) = m (C.map x))
    (hdeck : ∀ (g : PrintedReflectionGroup) x, K (g • x) = g • K x) :
    ∃ Ψ : C.puncturedSurface ≃ₜ B.puncturedSurface,
      (∀ z, cast (congrArg (fun T : GaloisCurveCover PrintedReflectionGroup 20 ↦ T.C)
        hc) (Ψ z).val = K z.val) ∧
      (∀ z, B.puncturedMap (Ψ z) = (hc.symm ▸ b : C.puncturedBase ≃ₜ B.puncturedBase)
        (C.puncturedMap z)) ∧
      ∀ (g : PrintedReflectionGroup) z, Ψ (g • z) = g • Ψ z := by
  subst B'
  refine ⟨K.subtype (punctured_mem_iff_of_base_move C B K m b hb hK), fun _ ↦ rfl,
    fun z ↦ Subtype.ext ((hK z.val).trans (hb (C.puncturedMap z)).symm),
    fun g z ↦ Subtype.ext (hdeck g z.val)⟩

set_option maxHeartbeats 400000 in
private theorem compact_meridian_fixes_infinity
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (hP : IsCoveringMap (puncturedConfigurationMap (printedCommonWindowFamily hcover hmono)))
    (j : Fin 17) (L : CompactLift (printedCommonWindowFamily hcover hmono) hP j)
    (z : (Cref).puncturedSurface)
    (hz : (Cref).puncturedMap z = centreInfinity referenceParameter) :
    L.val z.val = z.val := by
  let F := printedCommonWindowFamily hcover hmono
  let π := MarkedFullBaseGlobalSheet.projection
  let b := MarkedFullBaseTransportedSlits.horizontalReferenceMeridian j
  let inf := MarkedFullBaseDescent.infinitySection
  obtain ⟨J, hJ⟩ := MarkedCompactTotal.exists_puncturedFamilyHomeomorph F
    (Homeomorph.refl _) (fun _ ↦ rfl)
  let lift := MarkedReferenceMeridianGeometry.liftedSweep F hP j
  let u : C(unitInterval, MarkedFullBaseGlobalSheet.Total) :=
    ⟨fun t ↦ J.symm (lift (t, z)),
      J.symm.continuous.comp (lift.continuous.comp (continuous_id.prodMk continuous_const))⟩
  have hπ (t : unitInterval) : π (u t) = inf (b t) := by
    apply Subtype.ext
    have hv : (J (u t)).val = (lift (t, z)).val :=
      congrArg Subtype.val (J.apply_symm_apply (lift (t, z)))
    rw [hJ] at hv
    change MarkedCompactTotal.attach (.inl (u t)) = _ at hv
    change MarkedCompactTotal.baseMap (MarkedCompactTotal.attach (.inl (u t))) = _
    rw [hv]
    change (puncturedConfigurationMap F (lift (t, z))).val = _
    rw [MarkedReferenceMeridianGeometry.liftedSweep_projects F hP j t z, hz]
    rfl
  let r : Path (u 0) (u 1) := ⟨u, rfl, rfl⟩
  let ha : π (u 0) = inf referenceParameter := (hπ 0).trans (congrArg inf b.source)
  let he : π (u 1) = inf referenceParameter := (hπ 1).trans (congrArg inf b.target)
  let w : π ⁻¹' {inf referenceParameter} := ⟨u 0, ha⟩
  let q := (Path.Homotopic.Quotient.mk b).map inf
  have hq : q.cast ha he = (Path.Homotopic.Quotient.mk r).map ⟨π, hcover.continuous⟩ := by
    change (Path.Homotopic.Quotient.mk (b.map inf.continuous)).cast ha he =
      Path.Homotopic.Quotient.mk (r.map hcover.continuous)
    rw [← Path.Homotopic.Quotient.mk_cast]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t ↦ (hπ t).symm))
  have hret : u 1 = u 0 := calc
    u 1 = (hcover.monodromy ((Path.Homotopic.Quotient.mk r).map ⟨π, hcover.continuous⟩)
        ⟨u 0, rfl⟩).val := (congrArg Subtype.val (hcover.monodromy_map
          (Path.Homotopic.Quotient.mk r))).symm
    _ = (hcover.monodromy q w).val := by
      rw [← hq]
      exact MarkedCompactTotal.monodromy_cast_val hcover q ha he w
    _ = u 0 := congrArg Subtype.val
      (MarkedCompactTotal.MarkedCompactFibreProofs.infinity_loop_fixes hcover referenceParameter
        (Path.Homotopic.Quotient.mk b) w)
  have hl : lift (1, z) = lift (0, z) := J.symm.injective hret
  apply (F.fibre referenceParameter).injective
  apply Subtype.ext
  exact (L.property.1 z).trans ((congrArg Subtype.val hl).trans
    (congrArg Subtype.val (MarkedReferenceMeridianGeometry.liftedSweep_zero F hP j z)))

set_option maxHeartbeats 400000 in
theorem reference_meridian_based_pullback_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (hP : IsCoveringMap (puncturedConfigurationMap (printedCommonWindowFamily hcover hmono)))
    (D : Data) (h : MatchingMonodromy D)
    (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (A : AppendixCells) (j : Fin 17)
    (L : CompactLift (printedCommonWindowFamily hcover hmono) hP j) :
    ∃ (hc : Cref = (Geo).cover (index D))
      (Ψ : (C₀).puncturedSurface ≃ₜ (Cref).puncturedSurface)
      (E : (Cref).puncturedSurface ≃ₜ (Cref).puncturedSurface),
      (∀ z, cast (congrArg (fun C : GaloisCurveCover PrintedReflectionGroup 20 ↦ C.C) hc) (Ψ z).val = (endpointLift D h).val z.val) ∧
      (∀ z, (Cref).puncturedMap (Ψ z) = referenceMove ((C₀).puncturedMap z)) ∧
      (∀ (g : PrintedReflectionGroup) z, Ψ (g • z) = g • Ψ z) ∧
      (∀ z, (E z).val = L.val z.val) ∧
      let e := Ψ.trans (E.symm.trans Ψ.symm)
      ∃ hs : e (A.sheet : (C₀).puncturedSurface) = A.sheet,
        ∀ (γ : Π) (lift : Path (A.sheet : (C₀).puncturedSurface) A.sheet),
          let project := FundamentalGroup.mapOfEq
            ⟨(C₀).puncturedMap,
              (C₀).puncturedMap_isQuotientCoveringMap.isCoveringMap.continuous⟩ A.sheet.property
          let c := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk lift)
          project c = referenceClassEquiv γ →
          ∃ q : Π, referenceMeridianEndpoint j q = γ ∧
            project (FundamentalGroup.mapOfEq ⟨e, e.continuous⟩ hs c) = referenceClassEquiv q := by
  let hc : Cref = (Geo).cover (index D) :=
    href ▸ MarkedReferencePrymEndpoint.centre_eq D hr
  let a := MarkedReferencePrymEndpoint.anchor D
  let m := MarkedReferencePrymMotion.move markedRootPlumbingExponent a
  let b := MarkedReferencePrymEndpoint.puncturedMove a
  obtain ⟨Ψ, hΨ, hΨp, hΨg⟩ := transport_endpoint_projection hc
    (endpointLift D h).val b m (MarkedReferencePrymEndpoint.puncturedMove_val a)
    (endpointLift D h).property.1 (endpointLift D h).property.2
  have hp (z : (C₀).puncturedSurface) :
      (Cref).puncturedMap (Ψ z) = referenceMove ((C₀).puncturedMap z) :=
    (hΨp z).trans (congrArg (fun f : (C₀).puncturedBase ≃ₜ (Cref).puncturedBase ↦
      f ((C₀).puncturedMap z))
      (MarkedReferenceAppendixCells.referencePuncturedMove_eq D hr href))
  have hfix (t : Fin 20) :
      (MarkedFullBaseMeridianMotion.referenceSweep j).val.2 ((Cref).branch t) =
        (Cref).branch t := by
    rw [congrFun (MarkedFullBaseGlobalSheet.centre_branch referenceParameter) t]
    exact (MarkedFullBaseMeridianMotion.track j 1 t).trans
      (congrArg (fun v ↦ (MarkedFullBaseChart.position v t : OnePoint ℂ))
        (MarkedFullBaseTransportedSlits.horizontalReferenceMeridian j).target)
  let M := (MarkedFullBaseE3Assembly.centredBaseMove referenceParameter
    (MarkedFullBaseMeridianMotion.referenceSweep j).val.2 hfix).symm
  let E := L.val.subtype (punctured_mem_iff_of_base_move Cref Cref L.val
    (MarkedFullBaseMeridianMotion.referenceSweep j).val.2 M (fun _ ↦ rfl) L.property.2.1)
  refine ⟨hc, Ψ, E, hΨ, hp, hΨg, fun _ ↦ rfl, ?_⟩
  let x := (A.sheet : (C₀).puncturedSurface)
  have hb₀ : referenceMove appendixBasepoint = centreInfinity referenceParameter :=
    referenceMove.apply_symm_apply _
  have hx : (Cref).puncturedMap (Ψ x) = centreInfinity referenceParameter :=
    (hp x).trans ((congrArg referenceMove A.sheet.property).trans hb₀)
  have hE : E (Ψ x) = Ψ x :=
    Subtype.ext (compact_meridian_fixes_infinity hcover hmono hP j L (Ψ x) hx)
  have hE' : E.symm (Ψ x) = Ψ x :=
    (congrArg E.symm hE).symm.trans (E.symm_apply_apply _)
  let e := Ψ.trans (E.symm.trans Ψ.symm)
  have hs : e x = x := (congrArg Ψ.symm hE').trans (Ψ.symm_apply_apply x)
  refine ⟨hs, ?_⟩
  intro γ loop
  dsimp only
  intro hloop
  let f : C((C₀).puncturedSurface, (C₀).puncturedBase) :=
    ⟨(C₀).puncturedMap, (C₀).puncturedMap_isQuotientCoveringMap.isCoveringMap.continuous⟩
  let p := FundamentalGroup.mapOfEq f A.sheet.property
  let d := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk loop)
  let u := FundamentalGroup.mapOfEq ⟨e, e.continuous⟩ hs d
  let q := referenceClassEquiv.symm (p u)
  refine ⟨q, ?_, (referenceClassEquiv.apply_symm_apply (p u)).symm⟩
  have hs' : e.symm x = x := (congrArg e.symm hs).symm.trans (e.symm_apply_apply x)
  let R : C((C₀).puncturedBase, (Cref).puncturedBase) :=
    ⟨referenceMove, referenceMove.continuous⟩
  let T : C((Cref).puncturedBase, (Cref).puncturedBase) := ⟨M, M.continuous⟩
  have hT : T (centreInfinity referenceParameter) = centreInfinity referenceParameter := rfl
  let w := R.comp f
  have hw : w x = centreInfinity referenceParameter :=
    (congrArg referenceMove A.sheet.property).trans hb₀
  let v := T.comp w
  have hv : v x = centreInfinity referenceParameter := (congrArg T hw).trans hT
  have hinv : ∀ z, v z = w (e.symm z) := by
    intro z
    change M (referenceMove ((C₀).puncturedMap z)) =
      referenceMove ((C₀).puncturedMap (Ψ.symm (E (Ψ z))))
    rw [← hp z, ← hp (Ψ.symm (E (Ψ z))), Ψ.apply_symm_apply]
    exact (Subtype.ext (L.property.2.1 (Ψ z).val)).symm
  have h1 := rtc_mapOfEq_comp f R w A.sheet.property hb₀ hw (fun _ ↦ rfl) u
  have h2 := rtc_mapOfEq_comp w T v hw hT hv (fun _ ↦ rfl) u
  have h3 := rtc_mapOfEq_comp ⟨e.symm, e.symm.continuous⟩ w v hs' hw hv hinv u
  rw [show FundamentalGroup.mapOfEq ⟨e.symm, e.symm.continuous⟩ hs' u = d from
    b65r_mapOfEq_leftInverse e hs d] at h3
  have h4 := rtc_mapOfEq_comp f R w A.sheet.property hb₀ hw (fun _ ↦ rfl) d
  change FundamentalGroup.mapOfEq w hw u = q at h1
  change FundamentalGroup.mapOfEq v hv u =
    referenceMeridianEndpoint j (FundamentalGroup.mapOfEq w hw u) at h2
  change FundamentalGroup.mapOfEq w hw d = referenceClassEquiv.symm (p d) at h4
  have hγ : referenceClassEquiv.symm (p d) = γ :=
    (congrArg referenceClassEquiv.symm (show p d = referenceClassEquiv γ from hloop)).trans
      (referenceClassEquiv.symm_apply_apply γ)
  exact (congrArg (referenceMeridianEndpoint j) h1).symm.trans
    (h2.symm.trans (h3.trans (h4.trans hγ)))

open MarkedReferenceMeridianPointPushProofs
open MarkedFullBaseTransportedSlits (poweredSlitConjugator)
open MarkedPlumbingAtlasDefs (plumbingLeft plumbingRight)
open scoped Matrix

local notation "V" => Fin 6 → ParabolicK

set_option maxHeartbeats 400000 in
private theorem reference_endpoint_surjective (j : Fin 17) :
    Function.Surjective (referenceMeridianEndpoint j) := by
  have hfix (t : Fin 20) :
      (MarkedFullBaseMeridianMotion.referenceSweep j).val.2 ((Cref).branch t) =
        (Cref).branch t := by
    rw [congrFun (MarkedFullBaseGlobalSheet.centre_branch referenceParameter) t]
    exact (MarkedFullBaseMeridianMotion.track j 1 t).trans
      (congrArg (fun v ↦ (MarkedFullBaseChart.position v t : OnePoint ℂ))
        (MarkedFullBaseTransportedSlits.horizontalReferenceMeridian j).target)
  let M := MarkedFullBaseE3Assembly.centredBaseMove referenceParameter
    (MarkedFullBaseMeridianMotion.referenceSweep j).val.2 hfix
  have hM : M.symm (centreInfinity referenceParameter) = centreInfinity referenceParameter := rfl
  have hMi : M (centreInfinity referenceParameter) = centreInfinity referenceParameter :=
    (congrArg M hM).symm.trans (M.apply_symm_apply _)
  intro γ
  refine ⟨FundamentalGroup.mapOfEq ⟨M, M.continuous⟩ hMi γ, ?_⟩
  exact b65r_mapOfEq_leftInverse M hMi γ

set_option maxHeartbeats 400000 in
private theorem powered_conjugator_acts_trivially
    (j : Fin 17) (t : Fin 20) (ρ : Π →* Multiplicative (AddAut V))
    (hρ : ∀ t v, (ρ (poweredAppendixClasses t)).toAdd v = (printedParabolicTuple t).mulVec v) :
    ∀ v, (ρ (poweredSlitConjugator poweredAppendixClasses j t)).toAdd v = v := by
  let l := Fin.ofNat 20 (plumbingLeft j - 1)
  let r := Fin.ofNat 20 (plumbingRight j - 1)
  by_cases ht : l ≤ t ∧ t ≤ r
  · let labels := interval l r
    let w := (labels.reverse.map poweredAppendixClasses).prod
    let rev := (labels.reverse.map printedParabolicTuple).prod
    let fwd := (labels.map printedParabolicTuple).prod
    have hword : poweredSlitConjugator poweredAppendixClasses j t =
        (w ^ markedRootPlumbingExponent j)⁻¹ := if_pos ht
    have ha : ∀ v, (ρ w).toAdd v = rev *ᵥ v :=
      action_list_prod ρ poweredAppendixClasses hρ labels.reverse
    have hrf : rev * fwd = 1 := by
      have h := tuple_list_mul_reverse labels.reverse
      rwa [List.reverse_reverse] at h
    obtain ⟨hlr, hr19, hpar, hone, hperiod⟩ := interval_bounds j
    obtain ⟨_, hprod⟩ := interval_prefix_sum 0 (r.val - l.val) l r (by omega)
    have hnext : (r + 1).val = r.val + 1 := Fin.val_add_one_of_lt' (by omega)
    have hQ : pc_Q printedParabolicTuple l * fwd = pc_Q printedParabolicTuple (r + 1) :=
      hprod (r + 1) hnext
    have hlzero (h : l.val % 2 = 0) : pc_Q printedParabolicTuple l = 1 := by
      rw [printedParabolicTuple_prefix, if_pos h]
    have hrone (h : r.val % 2 = 1) : pc_Q printedParabolicTuple (r + 1) = 1 := by
      rw [printedParabolicTuple_prefix, if_pos (show (r + 1).val % 2 = 0 by omega)]
    have hact : ∀ v, (ρ (w ^ markedRootPlumbingExponent j)).toAdd v = v := by
      rcases hperiod with h₁ | h₂
      · obtain ⟨hl, hr⟩ := hone h₁
        rw [hlzero hl, one_mul, hrone hr] at hQ
        have hrev : rev = 1 := by rw [← hrf, hQ, mul_one]
        exact action_pow_trivial ρ w (fun v ↦ by rw [ha, hrev, Matrix.one_mulVec]) _
      · have hff : fwd * fwd = 1 := by
          rcases hpar with hl | hr
          · rw [hlzero hl, one_mul] at hQ
            rw [hQ, prefix_sq]
          · have hf : fwd = pc_Q printedParabolicTuple l := by
              rw [← one_mul fwd, ← prefix_sq l, mul_assoc, hQ, hrone hr, mul_one]
            rw [hf, prefix_sq]
        have hre : rev = fwd := by rw [← mul_one rev, ← hff, ← mul_assoc, hrf, one_mul]
        have hww : ∀ v, (ρ (w ^ 2)).toAdd v = v := fun v ↦ by
          rw [pow_two, map_mul, toAdd_mul, AddAut.add_apply, ha, ha, Matrix.mulVec_mulVec,
            hre, hff, Matrix.one_mulVec]
        have he : w ^ markedRootPlumbingExponent j = (w ^ 2) ^ markedRootPlumbingCenterOrder := by
          rw [markedRootPlumbingExponent, markedRootPlumbingSemisimplePeriod, h₂, mul_one,
            mul_comm, ← pow_mul]
        rw [he]
        exact action_pow_trivial ρ _ hww _
    have hunit : ρ (w ^ markedRootPlumbingExponent j) = 1 := by
      apply Multiplicative.toAdd.injective
      apply AddEquiv.ext
      intro v
      exact hact v
    intro v
    rw [hword, map_inv, hunit, inv_one, toAdd_one, AddAut.zero_apply]
  · have hword : poweredSlitConjugator poweredAppendixClasses j t = 1 := if_neg ht
    intro v
    rw [hword, map_one, toAdd_one, AddAut.zero_apply]

private theorem anchor_inverse_apply
    {C B : GaloisCurveCover PrintedReflectionGroup 20} (hc : C = B)
    (T : C.C ≃ₜ C.C) (hT : ∀ (g : PrintedReflectionGroup) x, T (g • x) = g • T x)
    (x : C.C) :
    (hc ▸ (⟨T, hT⟩ : {e : C.C ≃ₜ C.C //
      ∀ (g : PrintedReflectionGroup) x, e (g • x) = g • e x}) :
      {e : B.C ≃ₜ B.C // ∀ (g : PrintedReflectionGroup) x, e (g • x) = g • e x}).val
        (cast (congrArg (fun K : GaloisCurveCover PrintedReflectionGroup 20 ↦ K.C) hc) x) =
      cast (congrArg (fun K : GaloisCurveCover PrintedReflectionGroup 20 ↦ K.C) hc) (T x) := by
  subst B
  rfl

set_option maxHeartbeats 400000 in
private theorem attached_character_from_closed_period
    (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
    (x : HQ (P).X 1) (z : hg2_H1 ℤ (C₀).root)
    (loop : C(UnitAddCircle, (C₀).C))
    (hz : hg8_H1map A.cells z =
      ((SingularChainComplex ℤ (TopCat.of (C₀).C)).sc 1).moduleCatHomologyClass (loopCycle ℤ loop)) :
    (printedCurveFactor C₀).toCellularCharacters C₀ A.cells hv he ht x z =
      ((printedCurveFactor C₀).denominator : ℚ)⁻¹ *
        ((Geo).factor printedCoverBase).h1 C₀ x
          (MarkedReferenceFactorMark.projectedClosedPeriod printedCoverBase loop) := by
  let B := printedCurveFactor C₀
  have hperiod : attachedPeriodEquiv C₀ A.cells hv he ht z =
      MarkedReferenceFactorMark.closedPeriod C₀ loop :=
    (attachedPeriodEquiv_apply C₀ A.cells hv he ht z).trans
      (congrArg ((b6m_period_comparison (C₀).C).choose) hz)
  exact (B.toCellularCharacters_apply C₀ A.cells hv he ht x z).trans
    (congrArg (saturatedCharacterExtension (b4_groupEnd ℂ B.coefficient)
      B.denominator B.projector_sq (B.h1 C₀ x)) hperiod)

set_option maxHeartbeats 400000 in
private theorem compare_transport_period {a b : PrintedCoverIndex}
    (S : ((Geo).cover a).C ≃ₜ ((Geo).cover b).C)
    (hS : ∀ (g : PrintedReflectionGroup) x, S (g • x) = g • S x)
    (T : ((Geo).cover b).C ≃ₜ ((Geo).cover b).C)
    (hT : ∀ (g : PrintedReflectionGroup) x, T (g • x) = g • T x)
    (x : HQ (((Geo).toPrymFamily.fiber a).X) 1)
    (loop loop' : C(UnitAddCircle, ((Geo).cover a).C))
    (hloop : ∀ t, S (loop' t) = T (S (loop t))) :
    ((Geo).factor a).h1 ((Geo).cover a)
        (MarkedReferencePrymMotion.transport S hS (MarkedReferencePrymMotion.transport T hT
          ((MarkedReferencePrymMotion.transport S hS).symm x)))
        (MarkedReferenceFactorMark.projectedClosedPeriod a loop) =
      ((Geo).factor a).h1 ((Geo).cover a) x
        (MarkedReferenceFactorMark.projectedClosedPeriod a loop') := by
  let p := MarkedReferenceFactorMark.projectedClosedPeriod a
  let p' := MarkedReferenceFactorMark.projectedClosedPeriod b
  let mark := MarkedReferencePrymMotion.factorMark S hS
  let move := MarkedReferencePrymMotion.factorMark T hT
  let s : C(((Geo).cover a).C, ((Geo).cover b).C) := ⟨S, S.continuous⟩
  let t : C(((Geo).cover b).C, ((Geo).cover b).C) := ⟨T, T.continuous⟩
  have he : t.comp (s.comp loop) = s.comp loop' :=
    DFunLike.ext _ _ fun r ↦ (hloop r).symm
  have hperiod : move (mark (p loop)) = mark (p loop') := calc
    _ = move (p' (s.comp loop)) :=
      congrArg move (MarkedReferenceFactorMark.factorMark_closedPeriod S hS loop)
    _ = p' (t.comp (s.comp loop)) :=
      MarkedReferenceFactorMark.factorMark_closedPeriod T hT (s.comp loop)
    _ = p' (s.comp loop') := congrArg p' he
    _ = _ := (MarkedReferenceFactorMark.factorMark_closedPeriod S hS loop').symm
  let χ := ((Geo).factor a).h1 ((Geo).cover a)
  let χ' := ((Geo).factor b).h1 ((Geo).cover b)
  let A := MarkedReferencePrymMotion.transport S hS
  let B := MarkedReferencePrymMotion.transport T hT
  let y := A.symm x
  calc
    _ = χ' (B y) (mark (p loop)) :=
      MarkedReferencePrymMotion.transport_apply S hS (B y) (p loop)
    _ = χ' y (move (mark (p loop))) :=
      MarkedReferencePrymMotion.transport_apply T hT y (mark (p loop))
    _ = χ' y (mark (p loop')) := congrArg (χ' y) hperiod
    _ = χ (A y) (p loop') :=
      (MarkedReferencePrymMotion.transport_apply S hS y (p loop')).symm
    _ = _ := congrArg (fun v ↦ χ v (p loop')) (A.apply_symm_apply x)

open AppendixClosedLiftWord (Word wordClass edgeChain appendix_closed_word_path_chain
  appendix_closed_word_boundary appendix_closed_word_representative)
open MarkedReferenceBraidReadout (reference_word coordinate_word_character reference_word_shapiro)

set_option maxHeartbeats 400000 in
private theorem closed_word_coordinate_character
    (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
    (x : WithJ (HQ (P).X 1) ⟨(P).W.J, (P).W.J_sq⟩)
    (p : pc_Z printedParabolicTuple)
    (hp : A.coordinatesOf hv he ht x = printedParabolicBasis.equivFun (Submodule.Quotient.mk p))
    (ρ : Π →* Multiplicative (AddAut V)) (u : Π → V)
    (hu : (∀ a b, u (a * b) = u a + (ρ a).toAdd (u b)) ∧
      (∀ t v, (ρ (poweredAppendixClasses t)).toAdd v = (printedParabolicTuple t).mulVec v) ∧
      (∀ t, u (poweredAppendixClasses t) = pc_c printedParabolicTuple p.val t))
    (w : Word) (γ : Π) (hw : wordClass w = referenceClassEquiv γ)
    (hfix : (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite A.sheet
      (wordClass w) = 1)
    (z : LinearMap.ker (hg2_bd1 ℤ (C₀).root)) (hz : z.val = edgeChain 1 w) :
    (printedCurveFactor C₀).toCellularCharacters C₀ A.cells hv he ht
      (WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩ x) (Submodule.Quotient.mk z) =
      (-printedRootFunctional (u γ)).im := by
  let p' : pc_Z (printedCoverParabolicTuple printedCoverBase) :=
    ⟨p.val, by simpa only [printedCoverParabolicTuple_base] using p.property⟩
  have hp' : parabolicTupleEqEquiv printedCoverParabolicTuple_base (Submodule.Quotient.mk p') =
      Submodule.Quotient.mk p :=
    tupleEquiv_mk printedCoverParabolicTuple_base
      p.val p'.property p.property
  have hchar := coordinate_word_character A hv he ht x p hp p' hp' (Submodule.Quotient.mk z)
  have hread := reference_word_shapiro A w γ hw hfix p p' rfl ρ u hu z hz
  exact congrArg QuadraticAlgebra.im (hchar.symm.trans hread)

set_option maxHeartbeats 400000 in
private theorem reference_meridian_cocycle_transport (j : Fin 17) (i : I)
    (m : pc_Z printedParabolicTuple)
    (hm : m.val = MarkedReferenceMeridianGeometry.meridianParameters j i) :
    ∃ (inv : Π ≃* Π) (ρ : Π →* Multiplicative (AddAut V)) (u : Π → V),
      (∀ γ, referenceMeridianEndpoint j (inv γ) = γ) ∧
      ((∀ a b, u (a * b) = u a + (ρ a).toAdd (u b)) ∧
        (∀ t v, (ρ (poweredAppendixClasses t)).toAdd v = (printedParabolicTuple t).mulVec v) ∧
        (∀ t, u (poweredAppendixClasses t) =
          pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda i)) t)) ∧
      ((∀ a b, (u ∘ inv) (a * b) = (u ∘ inv) a + ((ρ.comp inv.toMonoidHom) a).toAdd ((u ∘ inv) b)) ∧
        (∀ t v, ((ρ.comp inv.toMonoidHom) (poweredAppendixClasses t)).toAdd v =
          (printedParabolicTuple t).mulVec v) ∧
        (∀ t, (u ∘ inv) (poweredAppendixClasses t) = pc_c printedParabolicTuple m.val t)) := by
  let inv := (MulEquiv.ofBijective (referenceMeridianEndpoint j)
    ⟨reference_meridian_endpoint_injective_aux j, reference_endpoint_surjective j⟩).symm
  obtain ⟨ρ, u, hu, hρ, hval⟩ := MarkedReferenceBraidReadout.marked_reference_appendix_cocycles
  obtain ⟨p, hp, hslots⟩ := MarkedReferenceFactorMark.point_push_preimage_slots j i ρ (u i)
    (hu i) hρ (hval i)
  have hs' : ∀ t, u i (inv (poweredAppendixClasses t)) = pc_c printedParabolicTuple m.val t := by
    intro t
    exact (hslots t _ (inv.symm_apply_apply _)).symm.trans
      (congrArg (fun a ↦ pc_c printedParabolicTuple a t) (hp.trans hm.symm))
  let ρ' := ρ.comp inv.toMonoidHom
  let u' := u i ∘ inv
  have hpres : ρ.comp (referenceMeridianEndpoint j) = ρ := by
    apply MonoidHom.eq_of_eqOn_dense MarkedFullBaseReferenceMonodromy.reference_powered_appendix_generates
    rintro _ ⟨t, rfl⟩
    let a := poweredSlitConjugator poweredAppendixClasses j t
    have ha : ρ a = 1 := by
      apply Multiplicative.toAdd.injective
      apply AddEquiv.ext
      intro x
      exact powered_conjugator_acts_trivially j t ρ hρ x
    have hw := MarkedFullBaseMeridianMotion.powered_meridian_endpoint_interval_word j t
    change referenceMeridianEndpoint j (poweredAppendixClasses t) =
      a * poweredAppendixClasses t * a⁻¹ at hw
    change ρ (referenceMeridianEndpoint j (poweredAppendixClasses t)) =
      ρ (poweredAppendixClasses t)
    rw [hw, map_mul, map_mul, map_inv, ha, inv_one, one_mul, mul_one]
  have hρ' (t : Fin 20) (v : V) :
      (ρ' (poweredAppendixClasses t)).toAdd v = (printedParabolicTuple t).mulVec v := by
    have ht := DFunLike.congr_fun hpres (inv (poweredAppendixClasses t))
    change ρ (referenceMeridianEndpoint j (inv (poweredAppendixClasses t))) =
      ρ (inv (poweredAppendixClasses t)) at ht
    rw [show referenceMeridianEndpoint j (inv (poweredAppendixClasses t)) =
      poweredAppendixClasses t from inv.symm_apply_apply _] at ht
    change (ρ (inv (poweredAppendixClasses t))).toAdd v = _
    rw [← ht, hρ]
  have hu' (a b : Π) : u' (a * b) = u' a + (ρ' a).toAdd (u' b) := by
    change u i (inv (a * b)) = u i (inv a) + (ρ (inv a)).toAdd (u i (inv b))
    rw [map_mul, hu]
  exact ⟨inv, ρ, u i, inv.symm_apply_apply, ⟨hu i, hρ, hval i⟩, ⟨hu', hρ', hs'⟩⟩

set_option maxHeartbeats 400000 in
private theorem compact_closed_word_character_transport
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
    (j : Fin 17) (L : CompactLift (printedCommonWindowFamily hcover hmono) hP j)
    (z : hg2_H1 ℤ (C₀).root) :
    ∃ (γ q : Π) (w w' : Word) (c c' : LinearMap.ker (hg2_bd1 ℤ (C₀).root))
      (_hw : (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite A.sheet
        (wordClass w) = 1)
      (_hw' : (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite A.sheet
        (wordClass w') = 1),
      referenceMeridianEndpoint j q = γ ∧ wordClass w = referenceClassEquiv γ ∧
      wordClass w' = referenceClassEquiv q ∧ c.val = edgeChain 1 w ∧
      c'.val = edgeChain 1 w' ∧ Submodule.Quotient.mk c = z ∧
      ∀ x : HQ (P).X 1, (printedCurveFactor C₀).toCellularCharacters C₀ A.cells hv he ht
        (comparison D h (MarkedReferencePrymMotion.transport (a := index D) (b := index D)
          (atAnchor D hr href L).val (atAnchor D hr href L).property ((comparison D h).symm x))) z =
        (printedCurveFactor C₀).toCellularCharacters C₀ A.cells hv he ht x
          (Submodule.Quotient.mk c') := by
  obtain ⟨hc, Ψ, E, hΨ, _, _, hE, hs, hread⟩ :=
    reference_meridian_based_pullback_aux hcover hmono hP D h hr href A j L
  let e := Ψ.trans (E.symm.trans Ψ.symm)
  let T := (atAnchor D hr href L).val
  let hT := (atAnchor D hr href L).property
  obtain ⟨w, hw, c, hcval, hcclass⟩ :=
    AppendixClosedLiftWordSpan.appendix_cellular_class_closed_word A z
  obtain ⟨β, lift, loop, hβ, hlift, hloop, _⟩ := appendix_closed_word_path_chain A w hw
  let γ := referenceClassEquiv.symm (wordClass w)
  have hγ : wordClass w = referenceClassEquiv γ := (referenceClassEquiv.apply_symm_apply _).symm
  let f : C((C₀).puncturedSurface, (C₀).puncturedBase) :=
    ⟨(C₀).puncturedMap, (C₀).puncturedMap_isQuotientCoveringMap.isCoveringMap.continuous⟩
  let proj := FundamentalGroup.mapOfEq f A.sheet.property
  let cl := FundamentalGroup.fromPath ⟦lift⟧
  have hlproj : proj cl = referenceClassEquiv γ := by
    rw [← hγ, ← hβ]
    exact (b65r_mapOfEq_fromPath f A.sheet.property lift).trans
      (congrArg (fun a ↦ FundamentalGroup.fromPath ⟦a⟧) (Path.ext (funext hlift)))
  obtain ⟨q, hq, hqproj⟩ := hread γ lift hlproj
  obtain ⟨w', hw'⟩ := reference_word q
  let lift' := (lift.map e.continuous).cast hs.symm hs.symm
  let β' := (lift'.map f.continuous).cast A.sheet.property.symm A.sheet.property.symm
  have hβ' : FundamentalGroup.fromPath ⟦β'⟧ = wordClass w' := by
    change FundamentalGroup.fromPath ⟦β'⟧ = _
    calc
      _ = proj (FundamentalGroup.fromPath ⟦lift'⟧) :=
        (b65r_mapOfEq_fromPath f A.sheet.property lift').symm
      _ = referenceClassEquiv q :=
        (congrArg proj (b65r_mapOfEq_fromPath ⟨e, e.continuous⟩ hs lift).symm).trans hqproj
      _ = _ := hw'.symm
  let cov := (C₀).puncturedMap_isQuotientCoveringMap
  have hwfix : cov.fundamentalGroupToMulOpposite A.sheet (wordClass w') = 1 := by
    rw [← hβ']
    exact cov.fundamentalGroupToMulOpposite_apply_mk_eq rfl lift'.source
      (lift'.target.trans (one_smul PrintedReflectionGroup _).symm)
  let c' : LinearMap.ker (hg2_bd1 ℤ (C₀).root) :=
    ⟨edgeChain 1 w', LinearMap.mem_ker.mpr (appendix_closed_word_boundary A w' hwfix)⟩
  let inc : C((C₀).puncturedSurface, (C₀).C) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨loop', hloop'⟩ := RiemannRochTop_path_circle_factor (lift'.map inc.continuous)
  have hz := appendix_closed_word_representative A w hw β hβ lift hlift loop hloop c hcval
  have hz' := appendix_closed_word_representative A w' hwfix β' hβ' lift' (fun _ ↦ rfl)
    loop' hloop' c' rfl
  have hepoint (v : (C₀).puncturedSurface) :
      (endpointLift D h).val (e v).val = T ((endpointLift D h).val v.val) := by
    let castC := cast (congrArg (fun B : GaloisCurveCover PrintedReflectionGroup 20 ↦ B.C) hc)
    have hTs (w : (Cref).C) : T (castC w) = castC (L.val.symm w) := by
      unfold T atAnchor
      exact anchor_inverse_apply hc L.val.symm _ w
    have hE' (v : (Cref).puncturedSurface) : (E.symm v).val = L.val.symm v.val :=
      (L.val.symm_apply_apply (E.symm v).val).symm.trans
        (congrArg L.val.symm ((hE (E.symm v)).symm.trans
          (congrArg Subtype.val (E.apply_symm_apply v))))
    rw [← hΨ (e v), ← hΨ v, hTs]
    change castC (Ψ (Ψ.symm (E.symm (Ψ v)))).val = castC (L.val.symm (Ψ v).val)
    rw [Ψ.apply_symm_apply, hE']
  have hloopT (t : UnitAddCircle) :
      (endpointLift D h).val (loop' t) = T ((endpointLift D h).val (loop t)) := by
    let u := AddCircle.equivIco (1 : ℝ) 0 t
    have hu : u.val ∈ Set.Ico (0 : ℝ) 1 := by simpa only [zero_add] using u.property
    let s : unitInterval := ⟨u.val, hu.1, hu.2.le⟩
    have hst : ((s : ℝ) : UnitAddCircle) = t := AddCircle.coe_equivIco
    rw [← hst, hloop' s, hloop s]
    exact hepoint (lift s)
  refine ⟨γ, q, w, w', c, c', hw, hwfix, hq, hγ, hw', hcval, rfl, hcclass, ?_⟩
  intro x
  have htperiod := compare_transport_period (a := printedCoverBase) (b := index D)
    (endpointLift D h).val (endpointLift D h).property.2 T hT x loop loop' hloopT
  let moved := comparison D h
    (MarkedReferencePrymMotion.transport T hT ((comparison D h).symm x))
  rw [← hcclass]
  exact (attached_character_from_closed_period A hv he ht moved _ loop hz).trans
    ((congrArg (fun v : ℚ ↦ ((printedCurveFactor C₀).denominator : ℚ)⁻¹ * v) htperiod).trans
      (attached_character_from_closed_period A hv he ht x _ loop' hz').symm)

set_option maxHeartbeats 400000 in
theorem reference_meridian_column_aux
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
    (j : Fin 17) (L : CompactLift (printedCommonWindowFamily hcover hmono) hP j) (i : I)
    (m : pc_Z printedParabolicTuple)
    (hm : m.val = MarkedReferenceMeridianGeometry.meridianParameters j i) :
      ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩).symm.trans
          ((A.coordinatesOf hv he ht).restrictScalars ℚ))
        (comparison D h
          ((MarkedReferencePrymMotion.transport (a := index D) (b := index D)
            (atAnchor D hr href L).val (atAnchor D hr href L).property)
          ((comparison D h).symm
          ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩)
          ((A.coordinatesOf hv he ht).symm (Pi.single i 1)))))) =
        printedParabolicBasis.equivFun (Submodule.Quotient.mk m) := by
  obtain ⟨inv, ρ, u, hinverse, hu, hu'⟩ :=
    reference_meridian_cocycle_transport j i m hm
  let J := WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩
  let coord := A.coordinatesOf hv he ht
  let x := coord.symm (Pi.single i 1)
  let y := coord.symm (printedParabolicBasis.equivFun (Submodule.Quotient.mk m))
  let T := (atAnchor D hr href L).val
  let hT := (atAnchor D hr href L).property
  let transported := comparison D h (MarkedReferencePrymMotion.transport T hT
    ((comparison D h).symm (J x)))
  change coord (J.symm transported) = _
  rw [← coord.apply_symm_apply (printedParabolicBasis.equivFun (Submodule.Quotient.mk m))]
  apply congrArg coord
  apply J.injective
  rw [J.apply_symm_apply]
  apply (printedCurveFactor C₀).toCellularCharacters_injective C₀ A.cells hv he ht
  apply AddMonoidHom.ext
  intro z
  obtain ⟨γ, q, w, w', c, c', hw, hwfix, hq, hγ, hw', hcval, hcval', hcclass, htransport⟩ :=
    compact_closed_word_character_transport hcover hmono hP D h hr href A hv he ht j L z
  have hinv : q = inv γ :=
    reference_meridian_endpoint_injective_aux j (hq.trans (hinverse γ).symm)
  let xparams : pc_Z printedParabolicTuple := ⟨_, printedParabolicParameters_mem i⟩
  have hx : coord x = printedParabolicBasis.equivFun (Submodule.Quotient.mk xparams) := by
    change coord (coord.symm (Pi.single i 1)) = printedParabolicBasis.equivFun (printedParabolicCocycle i)
    rw [coord.apply_symm_apply, ← printedParabolicBasis_apply]
    funext t
    simp only [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
  have hy := coord.apply_symm_apply (printedParabolicBasis.equivFun (Submodule.Quotient.mk m))
  have hfirst := closed_word_coordinate_character A hv he ht x xparams hx ρ u
    hu w' q hw' hwfix c' hcval'
  have hsecond := closed_word_coordinate_character A hv he ht y m hy
    (ρ.comp inv.toMonoidHom) (u ∘ inv) hu' w γ hγ hw c hcval
  exact (htransport (J x)).trans (hfirst.trans
    ((congrArg (fun v ↦ (-printedRootFunctional (u v)).im) hinv).trans
      (hsecond.symm.trans (congrArg (fun v ↦
        (printedCurveFactor C₀).toCellularCharacters C₀ A.cells hv he ht (J y) v) hcclass))))

#print axioms reference_meridian_endpoint_injective_aux
#print axioms reference_meridian_based_pullback_aux
#print axioms reference_meridian_column_aux

end HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianColumnProofs
