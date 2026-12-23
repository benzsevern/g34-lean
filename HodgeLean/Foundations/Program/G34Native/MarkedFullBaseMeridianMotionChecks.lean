module
-- shake: keep-all

import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianMotion
import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianCollapse
import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryLiftedSlice
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianEndpoint
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlitsChecks
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlitsChecks
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianRadialGapChecks
import all HodgeLean.Foundations.Program.G34Native.MarkedPhiMeridianTorusProofs
import Mathlib.Tactic.Ring

noncomputable section

open Set Topology HodgeLean.Foundations.Program
open scoped UpperHalfPlane

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianMotion

open MarkedPlumbingAtlasDefs
open MarkedFullBaseGlobalSheet (centreCover centreInfinity includeCentre referenceParameter
  referenceConfiguration)
open MarkedFullBaseDescent (Configuration infinitySection parameterMeridian)
open MarkedFullBaseTransportedSlits (horizontalReferenceMeridian
  horizontalReferenceMeridian_branchTrack)
open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses)

private def moving (k : Fin 17) : Finset (Fin 20) :=
  Finset.univ.filter (fun j ↦ k ∈ plumbingChain j)

private def stationary (k : Fin 17) : Finset (Fin 20) :=
  Finset.univ.filter (fun j ↦ k ∉ plumbingChain j)

private def leftLabel (k : Fin 17) : Fin 20 := Fin.ofNat 20 (plumbingLeft k - 1)

private theorem commonPrefix (k : Fin 17) (i : Fin 20) (hi : k ∈ plumbingChain i) :
    (plumbingChain i).takeWhile (· != k) =
      (plumbingChain (leftLabel k)).takeWhile (· != k) := by
  revert hi
  revert k i
  decide +kernel

private def scale (l : Fin 17) : ℂ :=
  ((markedRootPlumbingRadius : ℂ) * referenceParameter.val l) ^ markedRootPlumbingExponent l

private def centre (k : Fin 17) : ℂ :=
  plumbingPosition scale (plumbingCenter k) ((plumbingChain (leftLabel k)).takeWhile (· != k))

private theorem moving_nonempty (k : Fin 17) : (moving k).Nonempty := by
  exact ⟨leftLabel k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    revert k
    decide +kernel⟩⟩

private theorem stationary_nonempty (k : Fin 17) : (stationary k).Nonempty :=
  ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.not_mem_nil⟩⟩

private def radii (k : Fin 17) : ℝ × ℝ :=
  supportRadii (centre k) (MarkedFullBaseChart.position referenceParameter)
    (moving k) (stationary k) (moving_nonempty k) (stationary_nonempty k)

private theorem reference_gap (k : Fin 17) (i : Fin 20) (hi : i ∈ moving k)
    (j : Fin 20) (hj : j ∈ stationary k) :
    ‖MarkedFullBaseChart.position referenceParameter i - centre k‖ <
      ‖MarkedFullBaseChart.position referenceParameter j - centre k‖ := by
  have hmove : k ∈ plumbingChain i := (Finset.mem_filter.mp hi).2
  have hstay : k ∉ plumbingChain j := (Finset.mem_filter.mp hj).2
  unfold centre
  rw [← commonPrefix k i hmove]
  apply reference_support_gap_of_off_center k i j hmove hstay
  have hseparate := plumbing_positions_ne_at_single_collapse referenceScales k i j
    (fun l ↦ (referenceScales_norm_le l).trans (by norm_num))
    (fun l _ ↦ referenceScales_ne l) hmove hstay
  have ha := MarkedFullBaseTransportedSlits.powered_coordinate_branch_track referenceScales k 0 i
  have hb := MarkedFullBaseTransportedSlits.powered_coordinate_branch_track referenceScales k 0 j
  dsimp only at ha hb
  rw [mul_zero, if_pos hmove, zero_mul, add_zero] at ha
  rw [mul_zero, if_neg hstay] at hb
  rw [ha, hb] at hseparate
  exact hseparate.symm

private theorem initial (c : ℂ) (r : ℝ × ℝ) (n : ℕ) (z : OnePoint ℂ) :
    supportedMotion c r n 0 z = z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe w =>
      change (↑(Complex.exp (↑(((0 : ℝ) * n) * peripheralAnnulusAngle r.1 r.2
        ‖w + -c‖) * Complex.I) * (w + -c) + -(-c)) : OnePoint ℂ) = _
      simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul, neg_neg,
        neg_add_cancel_right]

private theorem jointContinuous (c : ℂ) (r : ℝ × ℝ) (n : ℕ) (hr : r.1 < r.2) :
    Continuous (fun v : unitInterval × OnePoint ℂ ↦ supportedMotion c r n v.1 v.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, z⟩
  induction z using OnePoint.rec with
  | coe w =>
      let e : unitInterval × ℂ → unitInterval × OnePoint ℂ :=
        Prod.map id ((↑) : ℂ → OnePoint ℂ)
      have he : IsOpenEmbedding e :=
        (Homeomorph.refl _).isOpenEmbedding.prodMap OnePoint.isOpenEmbedding_coe
      change ContinuousAt (fun v : unitInterval × OnePoint ℂ ↦
        supportedMotion c r n v.1 v.2) (e (t, w))
      rw [ContinuousAt, ← he.map_nhds_eq (t, w), Filter.tendsto_map'_iff]
      change ContinuousAt (fun v : unitInterval × ℂ ↦
        (↑(Complex.exp (↑(((v.1 : ℝ) * n) * peripheralAnnulusAngle r.1 r.2
          ‖v.2 + -c‖) * Complex.I) * (v.2 + -c) + -(-c)) : OnePoint ℂ)) (t, w)
      apply (OnePoint.continuous_coe.comp _).continuousAt
      have hθ := peripheral_annulus_angle_continuous r.1 r.2
      fun_prop
  | infty =>
      let K := Metric.closedBall c r.2
      have hopen : IsOpen (((↑) '' K : Set (OnePoint ℂ))ᶜ) :=
        OnePoint.isOpen_compl_image_coe.mpr
          ⟨Metric.isClosed_closedBall, ProperSpace.isCompact_closedBall _ _⟩
      have hnhds : Set.univ ×ˢ (((↑) '' K : Set (OnePoint ℂ))ᶜ) ∈
          nhds (t, (OnePoint.infty : OnePoint ℂ)) := by
        apply (isOpen_univ.prod hopen).mem_nhds
        simp
      apply continuousAt_snd.congr_of_eventuallyEq
      filter_upwards [hnhds] with v hv
      rcases v with ⟨q, w⟩
      induction w using OnePoint.rec with
      | infty => rfl
      | coe w =>
          have hout : r.2 ≤ ‖w + -c‖ := by
            apply le_of_lt
            apply lt_of_not_ge
            intro h
            exact hv.2 ⟨w, by simpa only [K, Metric.mem_closedBall, dist_eq_norm,
              sub_eq_add_neg] using h, rfl⟩
          change (↑(Complex.exp (↑(((q : ℝ) * n) * peripheralAnnulusAngle r.1 r.2
            ‖w + -c‖) * Complex.I) * (w + -c) + -(-c)) : OnePoint ℂ) = _
          rw [peripheral_annulus_angle_outer hr hout]
          simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, neg_neg,
            neg_add_cancel_right]

private theorem track (k : Fin 17)
    (t : unitInterval) (j : Fin 20) :
    supportedMotion (centre k) (radii k) (markedRootPlumbingExponent k) t
      (MarkedFullBaseChart.position referenceParameter j : OnePoint ℂ) =
        (MarkedFullBaseChart.position (horizontalReferenceMeridian k t) j : OnePoint ℂ) := by
  have hmotion := powered_meridian_supported_motion_tracks (centre k)
    (MarkedFullBaseChart.position referenceParameter) (moving k) (stationary k)
    (moving_nonempty k) (stationary_nonempty k) (reference_gap k) (markedRootPlumbingExponent k) t
  have hbranch := horizontalReferenceMeridian_branchTrack k t j
  dsimp only at hbranch hmotion
  by_cases hj : k ∈ plumbingChain j
  · rw [if_pos hj, commonPrefix k j hj] at hbranch
    rw [hbranch]
    have hphase :
        meridianPhase (t : ℝ) ^ markedRootPlumbingExponent k =
          Complex.exp (↑(((t : ℝ) * markedRootPlumbingExponent k) * (2 * Real.pi)) *
            Complex.I) := by
      unfold meridianPhase
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hphase]
    exact hmotion.2.2.1 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  · rw [if_neg hj] at hbranch
    rw [hbranch]
    exact hmotion.2.2.2 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

set_option quotPrecheck false in
local notation "Fibre" => FundamentalGroup (centreCover referenceParameter).puncturedBase
  (centreInfinity referenceParameter)
local notation "Total" => FundamentalGroup Configuration referenceConfiguration
set_option quotPrecheck false in
local notation "incl" => (FundamentalGroup.map (includeCentre referenceParameter)
  (centreInfinity referenceParameter) : Fibre →* Total)
set_option quotPrecheck false in
local infixl:70 " *ₜ " => @Mul.mul Total _

set_option maxHeartbeats 400000 in
/-- The supported horizontal motion on the actual powered reference meridian.
Source: `supportedSweep` and `reference_meridian_sweep_on_appendix_class`. -/
public def referenceSweep (j : Fin 17) :
    {p : C(unitInterval × GaloisCurveCover.puncturedBase (centreCover referenceParameter), Configuration) × (OnePoint ℂ ≃ₜ OnePoint ℂ) //
      (∀ z, p.1 (0, z) = includeCentre referenceParameter z) ∧
      ∀ z, (p.1 (1, z)).val = (referenceParameter, p.2 z.val)} := by
  let n := markedRootPlumbingExponent j
  have hr := (powered_meridian_supported_motion_tracks (centre j)
    (MarkedFullBaseChart.position referenceParameter) (moving j) (stationary j)
    (moving_nonempty j) (stationary_nonempty j) (reference_gap j) n 0).1
  let b := horizontalReferenceMeridian j
  refine ⟨⟨supportedSweep b (centre j) (radii j) n
    (jointContinuous _ _ _ hr) (track j), supportedMotion (centre j) (radii j) n 1⟩,
    ?_, ?_⟩
  · intro z
    apply Subtype.ext
    exact Prod.ext b.source (initial _ _ _ z.val)
  · intro z
    exact Prod.ext b.target rfl

example (j : Fin 17) (z : (centreCover referenceParameter).puncturedBase) :
    (referenceSweep j).val.1 (0, z) = includeCentre referenceParameter z :=
  (referenceSweep j).property.1 z

/-- The based fibre map from the supported motion for the actual reference meridian.
Source: G34 v1.5, Lemma 8.2; `horizontalReferenceMeridian_branchTrack`. -/
public def referenceMeridianEndpoint (k : Fin 17) : Fibre →* Fibre :=
  let b := horizontalReferenceMeridian k
  let hfix := fun l ↦ (track k 1 l).trans
    (congrArg (fun v ↦ (MarkedFullBaseChart.position v l : OnePoint ℂ)) b.target)
  let E := supportedEndpoint (centre k) (radii k) (markedRootPlumbingExponent k) hfix
  FundamentalGroup.mapOfEq E (show E (centreInfinity referenceParameter) =
    centreInfinity referenceParameter from rfl)

example (k : Fin 17) : referenceMeridianEndpoint k 1 = 1 :=
  map_one _

/-- Apply the sweep to the explicit powered Appendix A label.
Source: `powered_meridian_endpoint_action` and the horizontal reference path. -/
public theorem reference_meridian_sweep_on_appendix_class (k : Fin 17) (j : Fin 20) :
    let a : Total := FundamentalGroup.fromPath ⟦parameterMeridian k⟧
    a *ₜ incl (poweredAppendixClasses j) *ₜ a⁻¹ =
      incl (referenceMeridianEndpoint k (poweredAppendixClasses j)) := by
  unfold referenceMeridianEndpoint
  have hr : (radii k).1 < (radii k).2 :=
    (powered_meridian_supported_motion_tracks (centre k)
      (MarkedFullBaseChart.position referenceParameter) (moving k) (stationary k)
      (moving_nonempty k) (stationary_nonempty k) (reference_gap k)
      (markedRootPlumbingExponent k) 0).1
  apply powered_meridian_endpoint_action k (horizontalReferenceMeridian k) _ _ _
    (jointContinuous _ _ _ hr) (initial _ _ _) (htrack := track k)
  letI : SimplyConnectedSpace (Fin 17 → ℍ) := boundary_cover_simplyConnected 17
  unfold parameterMeridian boundary_loop horizontalReferenceMeridian
  exact (((SimplyConnectedSpace.paths_homotopic _
    (meridianHorizontal (fun _ ↦ markedRootPlumbingReference) k)).map
      (boundary_cover 17)).pathCast rfl
      (boundary_cover_deck k (fun _ ↦ markedRootPlumbingReference)).symm).map infinitySection

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianMotion
