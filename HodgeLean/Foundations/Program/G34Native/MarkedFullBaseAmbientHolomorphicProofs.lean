module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseAmbientHolomorphicDefs

import HodgeLean.Foundations.Program.PrymVariationFrames
import HodgeLean.Foundations.Program.RelativeTorusFamily
import Mathlib.Analysis.Convex.Contractible

public section

noncomputable section

open scoped Manifold ContDiff

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseAmbientHolomorphic

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily printedCommonWindow)
open MarkedPrintedBaseComparison (fullBaseIndex fullBasePeriods)

section

variable
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))

local notation "L" => fullBasePeriods hcover hmono walks
local notation "FL" => CommonPrymVariation.filtration fullBaseIndex

set_option maxHeartbeats 400000 in
theorem full_base_period_kernel_local_frames_aux
    (hmat : HasLocalPeriodKernelMatrices hcover hmono walks) :
    HasLocalPeriodKernelFrames hcover hmono walks := by
  classical
  intro c
  obtain ⟨U, hU, hc, hUo, hwindow, m, r, M, hM, hker⟩ := hmat c
  let val : boundary_punctured 17 → (Fin 17 → ℂ) := Subtype.val
  have hinj : Function.Injective val := Subtype.val_injective
  let W := val '' U
  have hWo : IsOpen W := (boundary_punctured 17).isOpen.isOpenMap_subtype_val U hUo
  let N := Function.extend val M (fun _ ↦ 0)
  have hN (b : boundary_punctured 17) : N (val b) = M b :=
    hinj.extend_apply M (fun _ ↦ 0) b
  have hentry (i j) : AnalyticOnNhd ℂ (fun z ↦ N z i j) W := by
    rintro _ ⟨b, hb, rfl⟩
    have hcoord : ContMDiffAt (𝓘(ℂ, Fin 17 → ℂ)) (𝓘(ℂ)) ω
        (fun x : boundary_punctured 17 ↦ M x i j) b := by
      have h := hM i j
      unfold b2_IsHolomorphicOn at h
      have hf := (h b hb).contMDiffAt (hUo.mem_nhds hb)
      let eval : (Fin (Module.finrank ℂ ℂ) → ℂ) →L[ℂ] ℂ :=
        (b2_coord ℂ).symm.toLinearMap.toContinuousLinearMap
      have he := eval.contDiff.contMDiff.contMDiffAt.comp b hf
      exact he.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦
        (b2_coord ℂ).symm_apply_apply (M x i j) |>.symm)
    have hcomp : ContMDiffAt (𝓘(ℂ, Fin 17 → ℂ)) (𝓘(ℂ)) ω
        (fun x : boundary_punctured 17 ↦ N (val x) i j) b := by
      exact hcoord.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦
        congrArg (fun A ↦ A i j) (hN x))
    exact (contMDiffAt_iff_contDiffAt.mp
      (contMDiffAt_subtype_iff.mp hcomp)).analyticAt
  have hrank : ∀ z ∈ W, (N z).rank = r := by
    rintro _ ⟨b, hb, rfl⟩
    rw [hN]
    exact (hker b hb).1
  obtain ⟨W', hW'o, hc', hW'W, frame, hframe, hbasis⟩ :=
    b63e_analytic_kernel_frame W hWo N hentry hrank (val c) ⟨c, hc, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW'o (val c) hc'
  let D := Metric.ball (val c) ε
  let V := val ⁻¹' D
  have hVc : c ∈ V := Metric.mem_ball_self hε
  have hDV : val '' V = D := by
    refine Set.Subset.antisymm (Set.image_preimage_subset val D) ?_
    intro z hz
    obtain ⟨b, _, rfl⟩ := hW'W (hball hz)
    exact ⟨b, hz, rfl⟩
  have hVU : V ⊆ U := by
    intro b hb
    obtain ⟨a, ha, hab⟩ := hW'W (hball hb)
    exact hinj hab ▸ ha
  have hV : IsSimplyConnected V := by
    apply Topology.IsEmbedding.subtypeVal.isSimplyConnected_image.mp
    change IsSimplyConnected (val '' V)
    rw [hDV]
    let : ContractibleSpace D :=
      (convex_ball (val c) ε).contractibleSpace ⟨val c, Metric.mem_ball_self hε⟩
    exact (inferInstance : SimplyConnectedSpace D)
  let e := b2_coord ((L).cFiber c)
  refine ⟨V, hV, hVc, Metric.isOpen_ball.preimage continuous_subtype_val,
    hVU.trans hwindow, _, fun i b ↦ e.symm (frame i (val b)), ?_, ?_⟩
  · intro i
    unfold b2_IsHolomorphicOn
    intro b hb
    have hf : ContMDiffAt (𝓘(ℂ, Fin 17 → ℂ)) (𝓘(ℂ, Fin (Module.finrank ℂ ((L).cFiber c)) → ℂ))
        ω (fun x : boundary_punctured 17 ↦ frame i (val x)) b :=
      ((hframe i (val b) (hball hb)).contDiffAt (n := ω)).contMDiffAt.comp b
        (contMDiff_subtype_val.contMDiffAt (x := b))
    exact (hf.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦
      e.apply_symm_apply (frame i (val x)))).contMDiffWithinAt
  · intro b hb
    have hbU := hVU hb
    obtain ⟨hli, hspan⟩ := hbasis (val b) (hball hb)
    refine ⟨hli.map' e.symm.toLinearMap (LinearMap.ker_eq_bot_of_injective e.symm.injective), ?_⟩
    let incl : V → U := fun x ↦ ⟨x.val, hVU x.property⟩
    have hincl : Continuous incl := continuous_subtype_val.subtype_mk _
    let : SimplyConnectedSpace V := hV.simplyConnectedSpace
    let p : Path (⟨b, hb⟩ : V) ⟨c, hVc⟩ := PathConnectedSpace.somePath _ _
    have hclass : b2_LatticeLocalSystem.classIn V hV ⟨b, hb⟩ ⟨c, hVc⟩ =
        b2_LatticeLocalSystem.classIn U hU ⟨b, hbU⟩ ⟨c, hc⟩ := by
      rw [b2_LatticeLocalSystem.b2f_classIn_eq V hV p,
        b2_LatticeLocalSystem.b2f_classIn_eq U hU (p.map hincl), Path.map_map]
    change Submodule.span ℂ (Set.range (e.symm ∘ fun i ↦ frame i (val b))) =
      (FL b).map ((L).flatTransport V hV ⟨b, hb⟩ ⟨c, hVc⟩).toLinearMap
    rw [Set.range_comp]
    change Submodule.span ℂ (e.symm.toLinearMap '' Set.range (fun i ↦ frame i (val b))) =
      (FL b).map ((L).flatTransport V hV ⟨b, hb⟩ ⟨c, hVc⟩).toLinearMap
    rw [← Submodule.map_span, hspan, hN, ← Submodule.comap_equiv_eq_map_symm e]
    change (LinearMap.ker (M b).mulVecLin).comap (b2_coord ((L).cFiber c)).toLinearMap =
      (FL b).map ((L).flatTransport V hV ⟨b, hb⟩ ⟨c, hVc⟩).toLinearMap
    rw [(hker b hbU).2, b2_LatticeLocalSystem.b2f_flatTransport_eq,
      b2_LatticeLocalSystem.b2f_flatTransport_eq, hclass]

end

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseAmbientHolomorphic
