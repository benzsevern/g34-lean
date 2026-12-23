module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseSectionKernel
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlitsChecks

import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromyExactness
import HodgeLean.Foundations.Program.RadialTransportIsotopy
import Mathlib.Algebra.Group.Subgroup.Map

import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlitsProofs
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlitsChecks
import HodgeLean.Foundations.Program.G34Native.PeripheralPresentationGeneration

public section

open Topology HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheet
  (centreCover centreInfinity includeCentre referenceConfiguration referenceParameter
    centre_branch position_injective)
open HodgeLean.Foundations.Program.G34Native.MarkedFullBaseDescent (Configuration)
open HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlitsChecks
  (poweredAppendixClasses)

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromy

private theorem reversedReferenceProduct {G : Type} [Group G] (γ : Fin 20 → G) :
    (List.ofFn (fun j ↦ γ j.rev)).reverse.prod = (List.ofFn γ).prod := by
  have h : (List.ofFn (Fin.rev : Fin 20 → Fin 20)).reverse = List.ofFn id := by decide
  have hm := congrArg (List.map γ) h
  rw [List.map_reverse, List.map_ofFn, List.map_ofFn] at hm
  exact congrArg List.prod hm

set_option maxHeartbeats 400000 in
theorem reference_powered_appendix_generates_aux :
    Subgroup.closure (Set.range poweredAppendixClasses) = ⊤ := by
  obtain ⟨y, γ, hp, hu, _, hs⟩ := MarkedCoverSlitPresentation.exists_reference
  let δ := fun j : Fin 20 ↦ γ j.rev
  have hd : Subgroup.closure (Set.range δ) = ⊤ := by
    apply peripheral_presentation_generates δ ((reversedReferenceProduct γ).trans hp)
    intro G _ v hv
    have hv' : (List.ofFn (fun j ↦ v j.rev)).prod = 1 := by
      rw [← reversedReferenceProduct (fun j ↦ v j.rev)]
      simpa only [Fin.rev_rev] using hv
    obtain ⟨φ, hφ, huniq⟩ := hu G (fun j ↦ v j.rev) hv'
    refine ⟨φ, fun j ↦ ?_, fun ψ hψ ↦ huniq ψ (fun j ↦ ?_)⟩
    · simpa only [δ, Fin.rev_rev] using hφ j.rev
    · simpa only [δ, Fin.rev_rev] using hψ j.rev
  obtain ⟨hy, hδ⟩ := MarkedFullBaseTransportedSlits.appendix_source_classes_compare y δ
    (by simpa only [δ, Fin.rev_rev] using hs)
  let e := MarkedFullBaseTransportedSlits.poweredReferencePuncturedChart
  let f : C(_, _) := ⟨e, e.continuous⟩
  let m := FundamentalGroup.mapOfEq f hy
  have hm : Function.Surjective m := by
    intro a
    obtain ⟨p, hp⟩ := Quotient.exists_rep a.asHom
    have he : y = e.symm (centreInfinity referenceParameter) := e.eq_symm_apply.mpr hy
    let q := (p.map e.symm.continuous).cast he he
    refine ⟨FundamentalGroup.fromPath ⟦q⟧, ?_⟩
    rw [FundamentalGroup.mapOfEq_apply]
    refine (congrArg FundamentalGroup.fromPath (congrArg Path.Homotopic.Quotient.mk ?_)).trans
      (congrArg FundamentalGroup.fromPath hp)
    apply Path.ext
    funext t
    exact e.apply_symm_apply (p t)
  have hrange : m '' Set.range δ = Set.range poweredAppendixClasses := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext hδ)
  rw [← hrange, ← MonoidHom.map_closure, hd, Subgroup.map_top_of_surjective m hm]

private theorem referenceCentre_nullhomotopic
    (p : Path (centreInfinity referenceParameter) (centreInfinity referenceParameter))
    (H : (p.map (includeCentre referenceParameter).continuous).Homotopy
      (Path.refl referenceConfiguration)) :
    p.Homotopic (Path.refl (centreInfinity referenceParameter)) := by
  let b (q : unitInterval × unitInterval) := referenceParameterProjection (H (q.2, q.1))
  have hb : Continuous b :=
    referenceParameterProjection.continuous.comp
      (H.continuous.comp (continuous_snd.prodMk continuous_fst))
  have hb0 (u : unitInterval) : b (u, 0) = referenceParameter :=
    congrArg referenceParameterProjection (H.apply_zero u)
  let Q (q : unitInterval × unitInterval) := MarkedFullBaseChart.position (b q)
  have hQ : Continuous Q := position_continuous.comp hb
  have hQi (q : unitInterval × unitInterval) : Function.Injective (Q q) :=
    fun _ _ h ↦ position_injective (b q) (congrArg OnePoint.some h)
  obtain ⟨F, hF, hF0, hbranch, hinfty⟩ := rtc_square_sphere Q hQ hQi
  obtain ⟨U, hU⟩ := rtc_family_inverse F (fun q ↦ hF q.1 q.2)
  let z (q : unitInterval × unitInterval) := U ((q.2, q.1), (H q).val.2)
  have hz : Continuous z :=
    U.continuous.comp ((continuous_snd.prodMk continuous_fst).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp H.continuous)))
  have havoid (q : unitInterval × unitInterval) :
      z q ∉ Set.range (centreCover referenceParameter).branch := by
    rintro ⟨j, hj⟩
    have hc := congrFun (centre_branch referenceParameter) j
    have hj' : (Q (q.2, 0) j : OnePoint ℂ) = z q := by
      change (MarkedFullBaseChart.position (b (q.2, 0)) j : OnePoint ℂ) = _
      rw [hb0, ← hc]
      exact hj
    have he := (hbranch q.2 q.1 j).symm.trans
      ((congrArg (fun w ↦ F ((q.2, q.1), w)) hj').trans (hU _ _).1)
    exact (H q).property ⟨j, he⟩
  have hzInf (q : unitInterval × unitInterval) (hq : (H q).val.2 = OnePoint.infty) :
      z q = OnePoint.infty := by
    change U ((q.2, q.1), (H q).val.2) = _
    rw [hq]
    exact (congrArg (fun w ↦ U ((q.2, q.1), w)) (hinfty q.2 q.1)).symm.trans
      (hU _ _).2
  have hzMem (q : unitInterval × unitInterval) :
      z q ∈ (centreCover referenceParameter).puncturedBase := havoid q
  refine ⟨{
    toContinuousMap := ⟨fun q ↦ ⟨z q, hzMem q⟩, hz.subtype_mk hzMem⟩
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro u
    apply Subtype.ext
    change U ((u, 0), (H (0, u)).val.2) = (p u).val
    rw [H.apply_zero]
    change U ((u, 0), (p u).val) = (p u).val
    exact (congrArg (fun w ↦ U ((u, 0), w)) (hF0 u _)).symm.trans (hU _ _).2
  · intro u
    apply Subtype.ext
    exact hzInf (1, u) (congrArg (fun w : Configuration ↦ w.val.2) (H.apply_one u))
  · intro t u hu
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · apply Subtype.ext
      change z (t, 0) = (p 0).val
      rw [p.source]
      exact hzInf (t, 0) (congrArg (fun w : Configuration ↦ w.val.2) (H.source t))
    · have he : u = 1 := Set.mem_singleton_iff.mp hu
      subst u
      apply Subtype.ext
      change z (t, 1) = (p 1).val
      rw [p.target]
      exact hzInf (t, 1) (congrArg (fun w : Configuration ↦ w.val.2) (H.target t))

theorem reference_centre_kernel_le_monodromy_aux
    (x : (centreCover referenceParameter).puncturedMap ⁻¹' {centreInfinity referenceParameter}) :
    (FundamentalGroup.map (includeCentre referenceParameter) (centreInfinity referenceParameter) :
      FundamentalGroup (centreCover referenceParameter).puncturedBase
        (centreInfinity referenceParameter) →* FundamentalGroup Configuration
        referenceConfiguration).ker ≤
      ((GaloisCurveCover.puncturedMap_isQuotientCoveringMap (centreCover referenceParameter))
        |>.fundamentalGroupToMulOpposite x).ker := by
  intro a ha
  obtain ⟨p, hp⟩ := Quotient.exists_rep a.asHom
  have he : a = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) :=
    congrArg FundamentalGroup.fromPath hp.symm
  subst a
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (p.map (includeCentre referenceParameter).continuous)) =
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl referenceConfiguration)) at ha
  obtain ⟨H⟩ := Quotient.exact (congrArg FundamentalGroup.toPath ha)
  have hpOne : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = 1 :=
    congrArg FundamentalGroup.fromPath (Quotient.sound (referenceCentre_nullhomotopic p H))
  rw [hpOne]
  exact Subgroup.one_mem _

#print axioms reference_powered_appendix_generates_aux
#print axioms reference_centre_kernel_le_monodromy_aux

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromy
