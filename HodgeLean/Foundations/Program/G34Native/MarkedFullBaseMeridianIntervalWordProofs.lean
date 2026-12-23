module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianMotionChecks

import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianMotionChecks
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianDetector
import HodgeLean.Foundations.Program.G34Native.InvertedCutSegments
import HodgeLean.Foundations.Program.G34Native.PeripheralSphereHalfplanePaths
import HodgeLean.Foundations.Program.G34Native.PeripheralSpherePresentation
import HodgeLean.Foundations.Program.G34Native.PeripheralBasedStemAction
import HodgeLean.Foundations.Program.G34Native.PeripheralStandardIntervalBoundaryPath
import HodgeLean.Foundations.Program.G34Native.PeripheralCrossingStemDifference
import HodgeLean.Foundations.Program.G34Native.PeripheralFixedPathMap
import HodgeLean.Foundations.Program.G34Native.PeripheralStemPrefixDifference
import HodgeLean.Foundations.Program.G34Native.PeripheralLoopSquareTransport
import HodgeLean.Foundations.Program.G34Native.PeripheralCircleSliceRegions
import HodgeLean.Foundations.Program.G34Native.PeripheralPathTripleSlices
import HodgeLean.Foundations.Program.G34Native.PeripheralPathTwoSlices
import HodgeLean.Foundations.Program.G34Native.PeripheralPathRegion
import HodgeLean.Foundations.Program.G34Native.PeripheralBoundaryBigon
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlitsChecks
import all HodgeLean.Foundations.Program.G34Native.MarkedCoverSlitPresentation

public section

noncomputable section

open Set Topology

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianMotion

open MarkedFullBaseTransportedSlits (poweredSlitConjugator)
open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses)
open MarkedFullBaseGlobalSheet (centreInfinity centreCover referenceParameter)

set_option quotPrecheck false in
local notation "Fibre" => FundamentalGroup (centreCover referenceParameter).puncturedBase
  (centreInfinity referenceParameter)

namespace MarkedFullBaseMeridianIntervalWordProofs

open MarkedFullBaseMeridianMotion (centre radii)

/-- Place both support edges strictly between the two attained radial extrema.
Source: `supportRadii` and `peripheralAnnulusAngle`. -/
private def collarRadii (k : Fin 17) : ℝ × ℝ :=
  let r := radii k
  ((2 * r.1 + r.2) / 3, (r.1 + 2 * r.2) / 3)

/-- The narrowed endpoint fixes every labelled branch.
Source: `supportedEndpoint` and `powered_meridian_supported_motion_tracks`. -/
def poweredIntervalCollarFixes (k : Fin 17) : Prop :=
  ∀ j : Fin 20, supportedMotion (centre k) (collarRadii k) (markedRootPlumbingExponent k) 1
    (MarkedFullBaseChart.position referenceParameter j : OnePoint ℂ) =
      (MarkedFullBaseChart.position referenceParameter j : OnePoint ℂ)

/-- Induced map of the supported endpoint with collars around the marks.
Source: `supportedEndpoint` and `FundamentalGroup.mapOfEq`. -/
def poweredIntervalCollarEndpoint (k : Fin 17) (hfix : poweredIntervalCollarFixes k) :
    Fibre →* Fibre :=
  let E := supportedEndpoint (centre k) (collarRadii k) (markedRootPlumbingExponent k)
    (by exact hfix)
  FundamentalGroup.mapOfEq E (show E (centreInfinity referenceParameter) =
    centreInfinity referenceParameter from rfl)

example (k : Fin 17) (hfix : poweredIntervalCollarFixes k) :
    poweredIntervalCollarEndpoint k hfix 1 = 1 := map_one _

private def varyingRadii (k : Fin 17) (t : unitInterval) : ℝ × ℝ :=
  let r := radii k
  let q := collarRadii k
  ((1 - (t : ℝ)) * r.1 + (t : ℝ) * q.1, (1 - (t : ℝ)) * r.2 + (t : ℝ) * q.2)

set_option maxHeartbeats 400000 in
private theorem varyingRadii_bounds (k : Fin 17) (t : unitInterval) :
    (radii k).1 ≤ (varyingRadii k t).1 ∧
      (varyingRadii k t).1 < (varyingRadii k t).2 ∧
      (varyingRadii k t).2 ≤ (radii k).2 := by
  have hr : (radii k).1 < (radii k).2 :=
    (powered_meridian_supported_motion_tracks (centre k)
      (MarkedFullBaseChart.position referenceParameter) (moving k) (stationary k)
      (moving_nonempty k) (stationary_nonempty k) (reference_gap k) (markedRootPlumbingExponent k) 0).1
  have ht := t.property.1
  unfold varyingRadii collarRadii
  dsimp only
  have hd := mul_nonneg ht (sub_nonneg.mpr hr.le)
  refine ⟨by linarith [hd], ?_, by linarith [hd]⟩
  have hu := mul_nonneg (sub_nonneg.mpr t.property.2)
    (sub_nonneg.mpr hr.le)
  linarith [hd, hu]

set_option maxHeartbeats 400000 in
private theorem varyingRadii_fixes (k : Fin 17) (t : unitInterval) (j : Fin 20) :
    supportedMotion (centre k) (varyingRadii k t) (markedRootPlumbingExponent k) 1
      (MarkedFullBaseChart.position referenceParameter j : OnePoint ℂ) =
        (MarkedFullBaseChart.position referenceParameter j : OnePoint ℂ) := by
  let x := MarkedFullBaseChart.position referenceParameter j
  let c := centre k
  let r := varyingRadii k t
  let n := markedRootPlumbingExponent k
  have hb := varyingRadii_bounds k t
  change (↑(Complex.exp (↑(((1 : ℝ) * n) * peripheralAnnulusAngle r.1 r.2
    ‖x + -c‖) * Complex.I) * (x + -c) + -(-c)) : OnePoint ℂ) = (x : OnePoint ℂ)
  simp only [one_mul, neg_neg, ← sub_eq_add_neg]
  by_cases hj : j ∈ moving k
  · have hx : ‖x - c‖ ≤ (radii k).1 :=
      Finset.le_sup' (fun i ↦ ‖MarkedFullBaseChart.position referenceParameter i - c‖) hj
    rw [peripheral_annulus_angle_inner hb.2.1 (hx.trans hb.1)]
    have he : Complex.exp (↑((n : ℝ) * (2 * Real.pi)) * Complex.I) = 1 := by
      rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul]
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, one_pow]
    rw [he, one_mul, sub_add_cancel]
  · have hs : j ∈ stationary k :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
    have hx : (radii k).2 ≤ ‖x - c‖ :=
      Finset.inf'_le (fun i ↦ ‖MarkedFullBaseChart.position referenceParameter i - c‖) hs
    rw [peripheral_annulus_angle_outer hb.2.1 (hb.2.2.trans hx)]
    rw [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, sub_add_cancel]

set_option maxHeartbeats 400000 in
private theorem varyingRadii_continuous (k : Fin 17) :
    Continuous (fun v : unitInterval × OnePoint ℂ ↦
      supportedMotion (centre k) (varyingRadii k v.1) (markedRootPlumbingExponent k) 1 v.2) := by
  let c := centre k
  let n := markedRootPlumbingExponent k
  rw [continuous_iff_continuousAt]
  rintro ⟨t, z⟩
  induction z using OnePoint.rec with
  | coe w =>
      let e : unitInterval × ℂ → unitInterval × OnePoint ℂ :=
        Prod.map id ((↑) : ℂ → OnePoint ℂ)
      have he : IsOpenEmbedding e :=
        (Homeomorph.refl _).isOpenEmbedding.prodMap OnePoint.isOpenEmbedding_coe
      change ContinuousAt _ (e (t, w))
      rw [ContinuousAt, ← he.map_nhds_eq (t, w), Filter.tendsto_map'_iff]
      change ContinuousAt (fun v : unitInterval × ℂ ↦
        (↑(Complex.exp (↑(((1 : ℝ) * n) * peripheralAnnulusAngle
          (varyingRadii k v.1).1 (varyingRadii k v.1).2 ‖v.2 + -c‖) * Complex.I) *
          (v.2 + -c) + -(-c)) : OnePoint ℂ)) (t, w)
      apply (OnePoint.continuous_coe.comp _).continuousAt
      have hr : Continuous (varyingRadii k) := by
        unfold varyingRadii
        dsimp only
        fun_prop
      have hfirst : Continuous (fun v : unitInterval × ℂ ↦ (varyingRadii k v.1).1) :=
        (hr.comp continuous_fst).fst
      have hsecond : Continuous (fun v : unitInterval × ℂ ↦ (varyingRadii k v.1).2) :=
        (hr.comp continuous_fst).snd
      have hnorm : Continuous (fun v : unitInterval × ℂ ↦ ‖v.2 + -c‖) := by fun_prop
      have hfrac : Continuous (fun v : unitInterval × ℂ ↦
          ((varyingRadii k v.1).2 - ‖v.2 + -c‖) /
            ((varyingRadii k v.1).2 - (varyingRadii k v.1).1)) :=
        (hsecond.sub hnorm).div (hsecond.sub hfirst)
          (fun v ↦ sub_ne_zero.mpr (varyingRadii_bounds k v.1).2.1.ne')
      unfold peripheralAnnulusAngle
      fun_prop
  | infty =>
      let K := Metric.closedBall c (radii k).2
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
          have hout : (radii k).2 ≤ ‖w + -c‖ := by
            apply le_of_lt
            apply lt_of_not_ge
            intro h
            exact hv.2 ⟨w, by simpa only [K, Metric.mem_closedBall, dist_eq_norm,
              sub_eq_add_neg] using h, rfl⟩
          have hb := varyingRadii_bounds k q
          change (↑(Complex.exp (↑(((1 : ℝ) * n) * peripheralAnnulusAngle
            (varyingRadii k q).1 (varyingRadii k q).2 ‖w + -c‖) * Complex.I) *
            (w + -c) + -(-c)) : OnePoint ℂ) = _
          rw [peripheral_annulus_angle_outer hb.2.1 (hb.2.2.trans hout)]
          simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, neg_neg,
            neg_add_cancel_right]

end MarkedFullBaseMeridianIntervalWordProofs

open MarkedFullBaseMeridianIntervalWordProofs (poweredIntervalCollarFixes
  poweredIntervalCollarEndpoint collarRadii varyingRadii varyingRadii_fixes varyingRadii_continuous)
open MarkedPlumbingAtlasDefs (plumbingLeft plumbingRight)

set_option maxHeartbeats 400000 in
theorem powered_interval_narrowed_endpoint_aux
    (k : Fin 17) :
    ∃ hfix : poweredIntervalCollarFixes k,
      poweredIntervalCollarEndpoint k hfix = referenceMeridianEndpoint k := by
  have hzero : varyingRadii k 0 = radii k := by
    simp [varyingRadii]
  have hone : varyingRadii k 1 = collarRadii k := by
    simp [varyingRadii]
  have hfix : poweredIntervalCollarFixes k := fun j ↦
    hone ▸ varyingRadii_fixes k 1 j
  refine ⟨hfix, ?_⟩
  let F (t : unitInterval) := supportedEndpoint (centre k) (varyingRadii k t)
    (markedRootPlumbingExponent k) (varyingRadii_fixes k t)
  let f := supportedEndpoint (centre k) (radii k) (markedRootPlumbingExponent k)
    (fun j ↦ hzero ▸ varyingRadii_fixes k 0 j)
  let g := supportedEndpoint (centre k) (collarRadii k) (markedRootPlumbingExponent k) hfix
  let y := centreInfinity referenceParameter
  have hf : f y = y := rfl
  have hg : g y = y := rfl
  change FundamentalGroup.mapOfEq g hg = FundamentalGroup.mapOfEq f hf
  let H : f.Homotopy g :=
    { toFun := fun v ↦ F v.1 v.2
      continuous_toFun := ((varyingRadii_continuous k).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun z ↦ Subtype.ext (congrArg (fun r ↦
        supportedMotion (centre k) r (markedRootPlumbingExponent k) 1 z.val) hzero)
      map_one_left := fun z ↦ Subtype.ext (congrArg (fun r ↦
        supportedMotion (centre k) r (markedRootPlumbingExponent k) 1 z.val) hone) }
  ext1 x
  obtain ⟨p, hp⟩ := Quotient.exists_rep x.toPath
  have hx : FundamentalGroup.fromPath ⟦p⟧ = x := congrArg FundamentalGroup.fromPath hp
  rw [← hx, FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
  obtain ⟨K⟩ := Path.Homotopic.map_trans_evalAt H p
  let a := (p.map f.continuous).cast hf.symm hf.symm
  let b := (p.map g.continuous).cast hg.symm hg.symm
  have hleft : ((p.map f.continuous).trans (H.evalAt y)).cast hf.symm hg.symm =
      a.trans (Path.refl y) := by ext t; rfl
  have hright : ((H.evalAt y).trans (p.map g.continuous)).cast hf.symm hg.symm =
      (Path.refl y).trans b := by ext t; rfl
  have hs : (a.trans (Path.refl y)).Homotopic ((Path.refl y).trans b) := by
    simpa only [hleft, hright] using
      (show (((p.map f.continuous).trans (H.evalAt y)).cast hf.symm hg.symm).Homotopic
        (((H.evalAt y).trans (p.map g.continuous)).cast hf.symm hg.symm) from
        ⟨K.pathCast hf.symm hg.symm⟩)
  have hab : a.Homotopic b :=
    Path.Homotopic.trans (Path.Homotopic.symm ⟨Path.Homotopy.transRefl a⟩)
      (Path.Homotopic.trans hs ⟨Path.Homotopy.reflTrans b⟩)
  exact congrArg FundamentalGroup.fromPath (Quotient.sound (Path.Homotopic.symm hab))

#print axioms powered_interval_narrowed_endpoint_aux

namespace MarkedFullBaseMeridianIntervalWordProofs

set_option quotPrecheck false in
local notation "X" => (centreCover referenceParameter).puncturedBase
local notation "o" => centreInfinity referenceParameter

/-- The narrowed support motion at time one on the punctured reference fibre.
Source: `supportedEndpoint` and the radii in `collarRadii`. -/
def collarMap (k : Fin 17) (hfix : poweredIntervalCollarFixes k) : C(X, X) :=
  supportedEndpoint (centre k) (collarRadii k) (markedRootPlumbingExponent k) hfix

/-- The narrowed endpoint retains the reference basepoint at infinity.
Source: `supportedMotion` fixes `OnePoint.infty`. -/
theorem collarMap_base (k : Fin 17) (hfix : poweredIntervalCollarFixes k) :
    collarMap k hfix o = o := by
  unfold collarMap
  rfl

example (k : Fin 17) (hfix : poweredIntervalCollarFixes k) :
    collarMap k hfix o = o := collarMap_base k hfix

/-- A stem that approaches its circle from the upper half-plane.
Source: Appendix A lower slit stems under inversion. -/
def upperStem {z : X} (stem : Path o z) : Prop :=
  ∀ t, (stem t : OnePoint ℂ) = OnePoint.infty ∨
    ∃ w : ℂ, (stem t : OnePoint ℂ) = (w : OnePoint ℂ) ∧ 0 < w.im

example : upperStem (Path.refl o) := fun _ ↦ Or.inl rfl

/-- A vertical approach from infinity followed by the positive inner collar circle.
Source: `peripheralAnnulusAngle` and `peripheral_positive_crossing_inverse_conjugation`. -/
def innerBoundary {z : X} (k : Fin 17) (approach : Path o z)
    (circle : Path z z) : Prop :=
  let r := (collarRadii k).1
  (∀ t, (approach t : OnePoint ℂ) = OnePoint.infty ∨
    ∃ y : ℝ, r ≤ y ∧ (approach t : OnePoint ℂ) = ((centre k + y * Complex.I : ℂ) : OnePoint ℂ)) ∧
  (∀ t, (circle t : OnePoint ℂ) =
    ((centre k + Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) *
      (r * Complex.I) : ℂ) : OnePoint ℂ))

example (k : Fin 17) {z : X} (approach : Path o z) (circle : Path z z)
    (h : innerBoundary k approach circle) :
    ∃ w : ℂ, (z : OnePoint ℂ) = (w : OnePoint ℂ) := by
  have hstart := h.2 0
  rw [circle.source] at hstart
  exact ⟨_, hstart⟩

/-- The stem endpoint is strictly inside the inner collar.
Source: the narrowed radius in `collarRadii`. -/
def insideInnerCollar (k : Fin 17) (z : X) : Prop :=
  ∃ w : ℂ, (z : OnePoint ℂ) = (w : OnePoint ℂ) ∧ ‖w - centre k‖ < (collarRadii k).1

example (k : Fin 17) : ¬ insideInnerCollar k o := by
  rintro ⟨w, hw, _⟩
  exact OnePoint.coe_ne_infty w hw.symm

open MarkedFullBaseTransportedSlits
open MarkedCoverSlitPresentation (referenceCoordinate referenceInversion referenceInversion_branches)
open MarkedPlumbingAtlasDefs (plumbingChain)

private theorem interior_chain (k : Fin 17) (j : Fin 20) :
    (Fin.ofNat 20 (plumbingLeft k - 1) ≤ j ∧
      j ≤ Fin.ofNat 20 (plumbingRight k - 1)) → k ∈ plumbingChain j := by
  revert k j
  decide +kernel

private theorem collar_mark_gap (k : Fin 17) (j : Fin 20) :
    let d := ‖MarkedFullBaseChart.position referenceParameter j - centre k‖
    (j ∈ moving k → d < (collarRadii k).1) ∧
      (j ∉ moving k → (collarRadii k).2 < d) := by
  have h := (varyingRadii_bounds k 0).1.trans_lt
    ((varyingRadii_bounds k 0).2.1.trans_le (varyingRadii_bounds k 0).2.2)
  dsimp only [collarRadii]
  constructor
  · intro hj
    have hb : ‖MarkedFullBaseChart.position referenceParameter j - centre k‖ ≤ (radii k).1 :=
      Finset.le_sup' (fun l ↦ ‖MarkedFullBaseChart.position referenceParameter l - centre k‖) hj
    linarith
  · intro hj
    have hs : j ∈ stationary k :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hm ↦
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)⟩
    have hb : (radii k).2 ≤ ‖MarkedFullBaseChart.position referenceParameter j - centre k‖ :=
      Finset.inf'_le (fun l ↦ ‖MarkedFullBaseChart.position referenceParameter l - centre k‖) hs
    linarith

private theorem interior_not_last (k : Fin 17) (j : Fin 20) :
    j ≤ Fin.ofNat 20 (plumbingRight k - 1) → j.rev ≠ 0 := by
  revert k j
  decide +kernel

private def slitToPowered :
    ↥(Set.range AppendixAffineCut.slitBranch)ᶜ ≃ₜ X :=
  referenceCoordinate.e.symm.trans poweredReferencePuncturedChart

private theorem slitToPowered_base : slitToPowered slitOrigin = o := by
  change poweredReferencePuncturedChart (referenceCoordinate.e.symm slitOrigin) = o
  rw [← appendixCoordinate_infty, Homeomorph.symm_apply_apply,
    poweredReferencePuncturedChart_infty]

private theorem slitToPowered_lower (z : ℂ) (hz : z.im < 0) :
    ∃ w : ℂ, (slitToPowered (lowerSlitPoint z hz) : OnePoint ℂ) =
      (w : OnePoint ℂ) ∧ 0 < w.im := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, Complex.zero_im] at hz
    exact (lt_irrefl _ hz)
  have hinv : referenceInversion.symm (z : OnePoint ℂ) =
      ((z⁻¹ + 19 : ℂ) : OnePoint ℂ) := by
    change (Homeomorph.addRight (-19 : ℂ)).onePointCongr.symm
      (b4cov_sphInv (z : OnePoint ℂ)) = _
    rw [b4cov_sphInv_coe hz0]
    change ((z⁻¹ + -(-19) : ℂ) : OnePoint ℂ) = _
    rw [neg_neg]
  refine ⟨⟨poweredReferenceRealChart (z⁻¹ + 19).re, (z⁻¹ + 19).im⟩, ?_, ?_⟩
  · change poweredReferenceSphereChart (referenceInversion.symm (z : OnePoint ℂ)) = _
    rw [hinv]
    rfl
  · change 0 < (z⁻¹ + 19).im
    rw [Complex.add_im, show (19 : ℂ).im = 0 by norm_num, add_zero, Complex.inv_im]
    exact div_pos (neg_pos.mpr hz) (Complex.normSq_pos.mpr hz0)

set_option maxHeartbeats 400000 in
theorem powered_interval_interior_representative_aux
    (k : Fin 17) (hfix : poweredIntervalCollarFixes k) (j : Fin 20)
    (hj : Fin.ofNat 20 (plumbingLeft k - 1) ≤ j ∧ j ≤ Fin.ofNat 20 (plumbingRight k - 1)) :
    ∃ (z : X) (stem : Path o z) (circle : Path z z),
      upperStem stem ∧
      insideInnerCollar k z ∧
      (∀ t, collarMap k hfix (circle t) = circle t) ∧
      FundamentalGroup.fromPath ⟦stem.trans (circle.trans stem.symm)⟧ = poweredAppendixClasses j := by
  classical
  obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr (interior_not_last k j hj.2)
  let c := centre k
  let x := MarkedFullBaseChart.position referenceParameter j
  let R := (collarRadii k).1
  have hgap : (radii k).1 < (radii k).2 := (varyingRadii_bounds k 0).1.trans_lt
    ((varyingRadii_bounds k 0).2.1.trans_le (varyingRadii_bounds k 0).2.2)
  have hx : ‖x - c‖ < R :=
    (collar_mark_gap k j).1
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, interior_chain k j hj⟩)
  let e := referenceInversion.symm.trans poweredReferenceSphereChart
  have he : e (AppendixAffineCut.slitPoint i : OnePoint ℂ) = (x : OnePoint ℂ) := by
    have hb := congrFun referenceInversion_branches i.succ
    change referenceInversion (AppendixAffineCut.affineBranch i.succ.rev) =
      (AppendixAffineCut.slitPoint i : OnePoint ℂ) at hb
    have hj' : i.succ.rev = j := by rw [hi, Fin.rev_rev]
    change poweredReferenceSphereChart (referenceInversion.symm
      (AppendixAffineCut.slitPoint i : OnePoint ℂ)) = _
    rw [← hb, Homeomorph.symm_apply_apply, hj', poweredReferenceSphereChart_branch,
      congrFun (MarkedFullBaseGlobalSheet.centre_branch referenceParameter) j]
  let U : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' Metric.ball c R
  have hU : IsOpen U := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have hpre : IsOpen ((fun w : ℂ ↦ e (w : OnePoint ℂ)) ⁻¹' U) :=
    hU.preimage (e.continuous.comp OnePoint.continuous_coe)
  have hxU : e (AppendixAffineCut.slitPoint i : OnePoint ℂ) ∈ U := by
    rw [he]
    exact ⟨x, by rwa [Metric.mem_ball, dist_eq_norm], rfl⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hpre.mem_nhds hxU)
  let r : ℝ := min (δ / 2) (1 / 400)
  have hr : 0 < r := lt_min (half_pos hδ) (by norm_num)
  have hsmall : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hrle : r ≤ 1 / 400 := min_le_right _ _
  let ρ (t : unitInterval) : ℝ := (1 - (t : ℝ)) * (1 / 400) + t.val * r
  have hρpos (t : unitInterval) : 0 < ρ t := by
    dsimp only [ρ]
    nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2)
      (sub_nonneg.mpr hrle), t.property.1]
  have hρle (t : unitInterval) : ρ t ≤ 1 / 400 := by
    dsimp only [ρ]
    nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr hrle)]
  have hρ₀ : ρ 0 = 1 / 400 := by simp [ρ]
  have hρ₁ : ρ 1 = r := by simp [ρ]
  have hav (v : unitInterval × unitInterval) :=
    finiteSlitCirclePoint_avoids i (ρ v.1) (hρpos v.1) (fun l hl ↦
      (hρle v.1).trans_lt ((by norm_num : (1 / 400 : ℝ) < 1 / 361).trans_le
        (appendixSlitRadius_gap i l hl))) v.2
  let Q : C(unitInterval × unitInterval, ↥(Set.range AppendixAffineCut.slitBranch)ᶜ) :=
    ⟨fun v ↦ ⟨_, hav v⟩, (OnePoint.continuous_coe.comp (by
      change Continuous (fun v : unitInterval × unitInterval ↦
        finiteSlitCirclePoint i (ρ v.1) v.2)
      unfold finiteSlitCirclePoint ρ
      fun_prop)).subtype_mk _⟩
  let F : C(unitInterval × unitInterval, X) :=
    ⟨fun v ↦ slitToPowered (Q v), slitToPowered.continuous.comp Q.continuous⟩
  let L := appendixFiniteSlitLasso i
  let a := (L.stem.map slitToPowered.continuous).cast slitToPowered_base.symm rfl
  obtain ⟨z, b, circle, hb, hc, hs⟩ := peripheral_square_loop_transport F
    (fun t ↦ by
      change slitToPowered (Q (t, 0)) = slitToPowered (Q (t, 1))
      apply congrArg slitToPowered
      apply Subtype.ext
      change (finiteSlitCirclePoint i (ρ t) 0 : OnePoint ℂ) = _
      congr 1
      simp [finiteSlitCirclePoint, Complex.ofReal_mul, Complex.exp_two_pi_mul_I])
    (L.circle.map slitToPowered.continuous) (fun t ↦ by
      change slitToPowered (Q (0, t)) = slitToPowered (L.circle t)
      apply congrArg slitToPowered
      apply Subtype.ext
      change (finiteSlitCirclePoint i (ρ 0) t : OnePoint ℂ) =
        (finiteSlitCirclePoint i (1 / 400) t : OnePoint ℂ)
      rw [hρ₀])
  have hcircle (t : unitInterval) : insideInnerCollar k (circle t) := by
    rw [hc]
    have hmem : finiteSlitCirclePoint i r t ∈ Metric.ball (AppendixAffineCut.slitPoint i) δ := by
      rw [Metric.mem_ball, dist_eq_norm, finiteSlitCirclePoint_norm i r hr]
      exact hsmall
    have h := hball hmem
    change e (finiteSlitCirclePoint i r t : OnePoint ℂ) ∈ U at h
    obtain ⟨w, hw, hew⟩ := h
    refine ⟨w, ?_, by simpa only [Metric.mem_ball, dist_eq_norm] using hw⟩
    change e (finiteSlitCirclePoint i (ρ 1) t : OnePoint ℂ) = _
    rw [hρ₁, ← hew]
  refine ⟨z, a.trans b, circle, ?_, ?_, ?_, ?_⟩
  · have ha (t : unitInterval) :
        (a t : OnePoint ℂ) = OnePoint.infty ∨
        ∃ w : ℂ, (a t : OnePoint ℂ) = (w : OnePoint ℂ) ∧ 0 < w.im := by
      rcases eq_or_lt_of_le t.property.1 with ht | ht
      · left
        have ht0 : t = 0 := Subtype.ext ht.symm
        rw [ht0, a.source]
        rfl
      · right
        let w := (t : ℝ) • finiteSlitCirclePoint i (1 / 400) 0
        have hw : w.im < 0 := by
          rw [Complex.smul_im]
          exact mul_neg_of_pos_of_neg ht (finiteSlitCirclePoint_start_im i _ (by norm_num))
        exact slitToPowered_lower w hw
    intro t
    have ht : (a.trans b) t ∈ Set.range a ∪ Set.range b := by
      rw [← Path.trans_range]
      exact ⟨t, rfl⟩
    rcases ht with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact hu ▸ ha u
    · rw [← hu, hb]
      exact Or.inr (slitToPowered_lower _ (finiteSlitCirclePoint_start_im i _ (hρpos u)))
  · simpa only [circle.source] using hcircle 0
  · intro t
    obtain ⟨w, hw, hnorm⟩ := hcircle t
    have hR : (collarRadii k).1 < (collarRadii k).2 := by
      unfold collarRadii
      dsimp only
      linarith
    apply Subtype.ext
    change supportedMotion c (collarRadii k) (markedRootPlumbingExponent k) 1
      (circle t : OnePoint ℂ) = (circle t : OnePoint ℂ)
    rw [hw]
    let n := markedRootPlumbingExponent k
    change (↑(Complex.exp (↑(((1 : ℝ) * n) * peripheralAnnulusAngle
      (collarRadii k).1 (collarRadii k).2 ‖w + -c‖) * Complex.I) *
      (w + -c) + -(-c)) : OnePoint ℂ) = (w : OnePoint ℂ)
    simp only [one_mul, neg_neg, ← sub_eq_add_neg]
    rw [peripheral_annulus_angle_inner hR hnorm.le]
    have he₁ : Complex.exp (↑((n : ℝ) * (2 * Real.pi)) * Complex.I) = 1 := by
      rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul]
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, one_pow]
    rw [he₁, one_mul, sub_add_cancel]
  · rw [← peripheral_loop_square_stem_transport a _ circle b hs]
    have hpath :
        poweredReferenceAppendixPath j =
          ((L.stem.trans (L.circle.trans L.stem.symm)).map slitToPowered.continuous).cast
            slitToPowered_base.symm slitToPowered_base.symm := by
      unfold poweredReferenceAppendixPath appendixSourceLoop appendixSlitLoop
      simp only [← hi, Fin.cases_succ, appendixFiniteSlitLoop, PeripheralLasso.loop]
      apply Path.ext
      funext t
      rfl
    change _ = FundamentalGroup.fromPath ⟦poweredReferenceAppendixPath j⟧
    rw [hpath, Path.map_trans, Path.map_trans, ← Path.map_symm]
    rfl

#print axioms powered_interval_interior_representative_aux

/-- A path staying in the closed inner disk, including its boundary.
Source: the inner radius of `poweredIntervalCollarFixes`. -/
def inClosedInnerCollar (k : Fin 17) {a z : X} (tail : Path a z) : Prop :=
  ∀ t, ∃ w : ℂ, (tail t : OnePoint ℂ) = (w : OnePoint ℂ) ∧
    ‖w - centre k‖ ≤ (collarRadii k).1

example (k : Fin 17) {a z : X} (tail : Path a z) (h : inClosedInnerCollar k tail) :
    ∃ w : ℂ, (a : OnePoint ℂ) = (w : OnePoint ℂ) := by
  obtain ⟨w, hw, _⟩ := h 0
  rw [tail.source] at hw
  exact ⟨w, hw⟩

private theorem upper_point_mem (w : ℂ) (hw : 0 < w.im) :
    (w : OnePoint ℂ) ∉ Set.range (centreCover referenceParameter).branch := by
  rintro ⟨j, hj⟩
  rw [congrFun (MarkedFullBaseGlobalSheet.centre_branch referenceParameter) j] at hj
  have he := congrArg Complex.im (OnePoint.coe_injective hj)
  rw [referencePosition_eq_real, Complex.ofReal_im] at he
  exact hw.ne' he.symm

private theorem centre_im (k : Fin 17) : (centre k).im = 0 := by
  unfold centre
  generalize (plumbingChain (leftLabel k)).takeWhile (· != k) = chain
  have hc (j : Fin 17) : (MarkedPlumbingAtlasDefs.plumbingCenter j).im = 0 := by
    simp [MarkedPlumbingAtlasDefs.plumbingCenter, Complex.div_im]
  induction chain with
  | nil => exact hc k
  | cons j chain ih =>
    have hs : (scale j).im = 0 := by
      unfold scale
      rw [referenceParameter_coordinate]
      simp only [markedRootPlumbingRadius, Complex.ofReal_one, one_mul,
        ← Complex.ofReal_pow, Complex.ofReal_im]
    simp only [MarkedPlumbingAtlasDefs.plumbingPosition, Complex.add_im, Complex.mul_im,
      Complex.sub_im, hc, ih, hs, sub_zero, mul_zero, zero_mul, add_zero]

private def poweredHeight (x : X) : ℝ :=
  OnePoint.rec 0 Complex.im (x : OnePoint ℂ)

private theorem powered_height_paths_homotopic {x y : X} (p q : Path x y)
    (ε : ℝ) (hε : ε ≠ 0)
    (hp : ∀ t, 0 ≤ ε * poweredHeight (p t))
    (hq : ∀ t, 0 ≤ ε * poweredHeight (q t)) : p.Homotopic q := by
  have hi : OnePoint.infty ∈ Set.range AppendixAffineCut.slitBranch := ⟨0, rfl⟩
  obtain ⟨E, hE⟩ := RiemannRochTop_affine_complement_homeomorph
    (Set.range AppendixAffineCut.slitBranch) hi
  let A : Set ℂ := {w | (w : OnePoint ℂ) ∈ Set.range AppendixAffineCut.slitBranch}
  let J : ↥Aᶜ ≃ₜ X := E.trans slitToPowered
  have hA (w : ℂ) (hw : w ∈ A) : w.im = 0 := by
    rcases hw with ⟨j, hj⟩
    induction j using Fin.cases with
    | zero => exact (OnePoint.coe_ne_infty w hj.symm).elim
    | succ j =>
      change (AppendixAffineCut.slitPoint j : OnePoint ℂ) = (w : OnePoint ℂ) at hj
      rw [← OnePoint.coe_injective hj]
      simp [AppendixAffineCut.slitPoint, Complex.div_im]
  have him (x : X) (hx : 0 ≤ ε * poweredHeight x) :
      0 ≤ -ε * (J.symm x : ℂ).im := by
    let w : ℂ := J.symm x
    change 0 ≤ -ε * w.im
    have he : (E (J.symm x) : OnePoint ℂ) = (w : OnePoint ℂ) := hE _
    have hval : (slitToPowered (E (J.symm x)) : OnePoint ℂ) = x :=
      congrArg Subtype.val (J.apply_symm_apply x)
    change poweredReferenceSphereChart (referenceInversion.symm (E (J.symm x) : OnePoint ℂ)) =
      (x : OnePoint ℂ) at hval
    rw [he] at hval
    by_cases hw0 : w = 0
    · simp only [hw0, Complex.zero_im, mul_zero, le_refl]
    have hform : referenceInversion.symm (w : OnePoint ℂ) =
        ((w⁻¹ + 19 : ℂ) : OnePoint ℂ) := by
      change (Homeomorph.addRight (-19 : ℂ)).onePointCongr.symm
        (b4cov_sphInv (w : OnePoint ℂ)) = _
      rw [b4cov_sphInv_coe hw0]
      change ((w⁻¹ + -(-19) : ℂ) : OnePoint ℂ) = _
      rw [neg_neg]
    rw [hform] at hval
    change ((⟨poweredReferenceRealChart (w⁻¹ + 19).re, (w⁻¹ + 19).im⟩ : ℂ) :
      OnePoint ℂ) = _ at hval
    unfold poweredHeight at hx
    rw [← hval] at hx
    change 0 ≤ ε * (w⁻¹ + 19).im at hx
    rw [Complex.add_im, show (19 : ℂ).im = 0 by norm_num, add_zero, Complex.inv_im,
      ← mul_div_assoc, mul_neg, ← neg_mul] at hx
    have hh := (le_div_iff₀ (Complex.normSq_pos.mpr hw0)).mp hx
    simpa only [zero_mul] using hh
  exact peripheral_chart_halfplane_paths_homotopic A hA J p q (-ε) (neg_ne_zero.mpr hε)
    (fun t ↦ him _ (hp t)) (fun t ↦ him _ (hq t))

private theorem upper_stems_homotopic {z : X} (p q : Path o z)
    (hp : upperStem p) (hq : upperStem q) : p.Homotopic q := by
  have h (x : X) (hx : (x : OnePoint ℂ) = OnePoint.infty ∨
      ∃ w : ℂ, (x : OnePoint ℂ) = (w : OnePoint ℂ) ∧ 0 < w.im) :
      0 ≤ (1 : ℝ) * poweredHeight x := by
    rcases hx with hx | ⟨w, hw, hi⟩
    · rw [one_mul, poweredHeight, hx]
      exact le_rfl
    · rw [one_mul, poweredHeight, hw]
      exact hi.le
  exact powered_height_paths_homotopic p q 1 one_ne_zero
    (fun t ↦ h _ (hp t)) (fun t ↦ h _ (hq t))

set_option maxHeartbeats 400000 in
/-- Replace an upper stem by a vertical approach and a tail inside the inner collar.
Source: the upper-half-plane path comparison through the reference inversion chart. -/
theorem powered_interval_upper_radial_stem_aux
    (k : Fin 17) {z : X} (stem : Path o z)
    (hupper : upperStem stem) (hinner : insideInnerCollar k z) :
    ∃ (a : X) (approach : Path o a) (circle : Path a a) (tail : Path a z),
      innerBoundary k approach circle ∧ inClosedInnerCollar k tail ∧
      stem.Homotopic (approach.trans tail) := by
  obtain ⟨w, hw, hdist⟩ := hinner
  have hwim : 0 < w.im := by
    rcases hupper 1 with h | ⟨v, hv, hi⟩
    · rw [stem.target, hw] at h
      exact (OnePoint.coe_ne_infty w h).elim
    · rw [stem.target, hw] at hv
      rwa [OnePoint.coe_injective hv]
  let c := centre k
  let r := (collarRadii k).1
  have hr : 0 < r := (norm_nonneg _).trans_lt hdist
  let b : ℂ := c + (r : ℂ) * Complex.I
  have himy (y : ℝ) : (c + (y : ℂ) * Complex.I).im = y := by
    simp [c, centre_im, Complex.mul_im]
  let a : X := ⟨b, upper_point_mem b (by rwa [himy])⟩
  let f (t : unitInterval) := cutInversion c
    (((t : ℝ) • (((r : ℂ) * Complex.I)⁻¹) : ℂ) : OnePoint ℂ)
  have hf (t : unitInterval) : f t = OnePoint.infty ∨
      ∃ y : ℝ, r ≤ y ∧ f t = ((c + (y : ℂ) * Complex.I : ℂ) : OnePoint ℂ) := by
    rcases eq_or_lt_of_le t.property.1 with ht | ht
    · left
      simp only [f, ← ht, zero_smul, cutInversion_zero]
    · right
      refine ⟨r / t.val, (le_div_iff₀ ht).2 ?_, ?_⟩
      · nlinarith [mul_nonneg hr.le (sub_nonneg.mpr t.property.2)]
      · have hn : ((r : ℂ) * Complex.I) ≠ 0 :=
          mul_ne_zero (by exact_mod_cast hr.ne') Complex.I_ne_zero
        have ht' : ((t.val : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
        have he : (t : ℝ) • (((r : ℂ) * Complex.I)⁻¹) =
            ((c + (↑(r / t.val) : ℂ) * Complex.I) - c)⁻¹ := by
          rw [add_sub_cancel_left, Complex.real_smul, Complex.ofReal_div]
          field_simp [hn, ht', Complex.I_ne_zero] <;> ring
        rw [show f t = cutInversion c (((t : ℝ) • (((r : ℂ) * Complex.I)⁻¹) : ℂ) :
          OnePoint ℂ) from rfl, he, cutInversion_displacement]
        rw [ne_eq, add_eq_left]
        exact mul_ne_zero (by exact_mod_cast (div_pos hr ht).ne') Complex.I_ne_zero
  have hav (t : unitInterval) : f t ∉ Set.range (centreCover referenceParameter).branch := by
    rcases hf t with h | ⟨y, hy, h⟩
    · rw [h]
      exact (centreInfinity referenceParameter).property
    · rw [h]
      exact upper_point_mem _ (by rw [himy]; exact hr.trans_le hy)
  let approach : Path o a :=
    { toFun := fun t ↦ ⟨f t, hav t⟩
      continuous_toFun := ((cutInversion c).continuous.comp
        (OnePoint.continuous_coe.comp (by fun_prop))).subtype_mk _
      source' := Subtype.ext (by
        change f 0 = OnePoint.infty
        simp [f])
      target' := Subtype.ext (by
        change f 1 = (b : OnePoint ℂ)
        simp only [f, Set.Icc.coe_one, one_smul]
        have hn : ((r : ℂ) * Complex.I) ≠ 0 :=
          mul_ne_zero (by exact_mod_cast hr.ne') Complex.I_ne_zero
        have he : b - c = (r : ℂ) * Complex.I := add_sub_cancel_left _ _
        rw [← he]
        exact cutInversion_displacement (sub_ne_zero.mp (he.symm ▸ hn))) }
  let g (t : unitInterval) := c + Complex.exp
    ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * ((r : ℂ) * Complex.I)
  have hg (t : unitInterval) : ‖g t - c‖ = r := by
    rw [show g t - c = _ from add_sub_cancel_left _ _, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hgv (t : unitInterval) : (g t : OnePoint ℂ) ∉
      Set.range (centreCover referenceParameter).branch := by
    rintro ⟨j, hj⟩
    rw [congrFun (MarkedFullBaseGlobalSheet.centre_branch referenceParameter) j] at hj
    have hm := collar_mark_gap k j
    rw [OnePoint.coe_injective hj, hg] at hm
    by_cases hjm : j ∈ moving k
    · exact (lt_irrefl _ (hm.1 hjm))
    · have hb := (varyingRadii_bounds k 1).2.1
      have he : varyingRadii k 1 = collarRadii k := by simp [varyingRadii]
      rw [he] at hb
      exact (lt_asymm hb (hm.2 hjm))
  let circle : Path a a :=
    { toFun := fun t ↦ ⟨g t, hgv t⟩
      continuous_toFun := (OnePoint.continuous_coe.comp (by unfold g; fun_prop)).subtype_mk _
      source' := Subtype.ext (by
        change (g 0 : OnePoint ℂ) = (b : OnePoint ℂ)
        simp [g, b])
      target' := Subtype.ext (by
        change (g 1 : OnePoint ℂ) = (b : OnePoint ℂ)
        simp [g, b, Complex.ofReal_mul, Complex.exp_two_pi_mul_I]) }
  let d (t : unitInterval) : ℂ := (1 - (t : ℝ)) • b + (t : ℝ) • w
  have hd (t : unitInterval) : 0 < (d t).im := by
    have ht := t.property
    change 0 < ((1 - (t : ℝ)) • (c + (r : ℂ) * Complex.I) + (t : ℝ) • w).im
    rw [Complex.add_im, Complex.smul_im, Complex.smul_im, himy]
    calc
      0 < min r w.im := lt_min hr hwim
      _ = (1 - (t : ℝ)) * min r w.im + (t : ℝ) * min r w.im := by ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left (min_le_right _ _) ht.1)
  let tail : Path a z :=
    { toFun := fun t ↦ ⟨d t, upper_point_mem _ (hd t)⟩
      continuous_toFun := (OnePoint.continuous_coe.comp (by unfold d; fun_prop)).subtype_mk _
      source' := Subtype.ext (by
        change (d 0 : OnePoint ℂ) = (b : OnePoint ℂ)
        simp [d])
      target' := Subtype.ext (by
        change (d 1 : OnePoint ℂ) = (z : OnePoint ℂ)
        simpa [d] using hw.symm) }
  refine ⟨a, approach, circle, tail, ⟨hf, fun _ ↦ rfl⟩, ?_, ?_⟩
  · intro t
    refine ⟨d t, rfl, ?_⟩
    have hb : ‖b - c‖ ≤ r := by
      rw [show b - c = (r : ℂ) * Complex.I from add_sub_cancel_left _ _,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    have hc := (convex_closedBall c r)
      (show b ∈ Metric.closedBall c r by rwa [Metric.mem_closedBall, dist_eq_norm])
      (show w ∈ Metric.closedBall c r by rw [Metric.mem_closedBall, dist_eq_norm]; exact hdist.le)
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
    simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hc
  · apply upper_stems_homotopic stem _ hupper
    intro t
    have ht : (approach.trans tail) t ∈ Set.range approach ∪ Set.range tail := by
      rw [← Path.trans_range]
      exact ⟨t, rfl⟩
    rcases ht with ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [← hu]
      rcases hf u with h | ⟨y, hy, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨_, h, by rw [himy]; exact hr.trans_le hy⟩
    · rw [← hu]
      exact Or.inr ⟨_, rfl, hd u⟩

#print axioms powered_interval_upper_radial_stem_aux

-- The last finite slit index gives the powered label-zero stem.
example (ρ : ℝ) (hρ : 0 < ρ) (t : unitInterval) (ht : 0 < (t : ℝ)) :
    (18 : Fin 19).succ.rev = (0 : Fin 20) ∧
    ((t : ℝ) • finiteSlitCirclePoint 18 ρ 0).im < 0 ∧
    markedRootPlumbingExponent 0 = 6 := by
  refine ⟨by decide, ?_, by decide⟩
  rw [Complex.smul_im]
  exact mul_neg_of_pos_of_neg ht (finiteSlitCirclePoint_start_im 18 ρ hρ)

private theorem collar_span (k : Fin 17) : (collarRadii k).1 < (collarRadii k).2 := by
  have h := (varyingRadii_bounds k 1).2.1
  have he : varyingRadii k 1 = collarRadii k := by simp [varyingRadii]
  rwa [he] at h

private theorem collar_band_avoids (k : Fin 17) (w : ℂ)
    (hi : (collarRadii k).1 ≤ ‖w - centre k‖)
    (ho : ‖w - centre k‖ ≤ (collarRadii k).2) :
    (w : OnePoint ℂ) ∉ Set.range (centreCover referenceParameter).branch := by
  rintro ⟨j, hj⟩
  rw [congrFun (MarkedFullBaseGlobalSheet.centre_branch referenceParameter) j] at hj
  have hm := collar_mark_gap k j
  rw [OnePoint.coe_injective hj] at hm
  by_cases hjm : j ∈ moving k
  · exact (hm.1 hjm).not_ge hi
  · exact (hm.2 hjm).not_ge ho

private def collarTurn (k : Fin 17) (hr : 0 < (collarRadii k).1) (u : ℝ) : X :=
  let c := centre k
  let r := (collarRadii k).1
  let w := c + Complex.exp (↑(u * (2 * Real.pi)) * Complex.I) * ((r : ℂ) * Complex.I)
  ⟨w, by
    have hw : ‖w - c‖ = r := by
      change ‖centre k + Complex.exp (↑(u * (2 * Real.pi)) * Complex.I) *
        (((collarRadii k).1 : ℂ) * Complex.I) - centre k‖ = (collarRadii k).1
      simp only [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.norm_I, mul_one, one_mul]
    exact collar_band_avoids k w (by rw [hw]) (by rw [hw]; exact (collar_span k).le)⟩

private theorem collarTurn_continuous (k : Fin 17) (hr : 0 < (collarRadii k).1) :
    Continuous (collarTurn k hr) := by
  apply Continuous.subtype_mk
  apply OnePoint.continuous_coe.comp
  change Continuous (fun u : ℝ ↦ centre k +
    Complex.exp (↑(u * (2 * Real.pi)) * Complex.I) * (((collarRadii k).1 : ℂ) * Complex.I))
  fun_prop

private theorem collarTurn_add_nat (k : Fin 17) (hr : 0 < (collarRadii k).1)
    (u : ℝ) (m : ℕ) : collarTurn k hr (u + m) = collarTurn k hr u := by
  apply Subtype.ext
  apply congrArg OnePoint.some
  change centre k + Complex.exp (↑((u + m) * (2 * Real.pi)) * Complex.I) *
      (((collarRadii k).1 : ℂ) * Complex.I) =
    centre k + Complex.exp (↑(u * (2 * Real.pi)) * Complex.I) *
      (((collarRadii k).1 : ℂ) * Complex.I)
  rw [add_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
  have he : Complex.exp (↑((m : ℝ) * (2 * Real.pi)) * Complex.I) = 1 := by
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, one_pow]
  rw [he, mul_one]

private def collarTurnPath (k : Fin 17) (hr : 0 < (collarRadii k).1)
    (m : ℕ) : Path (collarTurn k hr 0) (collarTurn k hr 0) where
  toFun t := collarTurn k hr ((m : ℝ) * t.val)
  continuous_toFun := (collarTurn_continuous k hr).comp
    (continuous_const.mul continuous_subtype_val)
  source' := by simp
  target' := by simpa only [Set.Icc.coe_one, mul_one, zero_add] using
    collarTurn_add_nat k hr 0 m

private theorem collarTurnPath_succ (k : Fin 17) (hr : 0 < (collarRadii k).1) (m : ℕ) :
    ((collarTurnPath k hr m).trans (collarTurnPath k hr 1)).Homotopic
      (collarTurnPath k hr (m + 1)) := by
  let F : C(unitInterval × unitInterval, X) :=
    ⟨fun v ↦ collarTurn k hr ((m : ℝ) * v.1.val + v.2.val),
      (collarTurn_continuous k hr).comp (by fun_prop)⟩
  let D : Path ((0 : unitInterval), (0 : unitInterval))
      ((1 : unitInterval), (1 : unitInterval)) :=
    { toFun := fun t ↦ (t, t)
      continuous_toFun := continuous_id.prodMk continuous_id
      source' := rfl
      target' := rfl }
  have hs : F (0, 0) = collarTurn k hr 0 := by simp [F]
  have hm : F (1, 0) = collarTurn k hr 0 := by
    change collarTurn k hr ((m : ℝ) * 1 + 0) = collarTurn k hr 0
    simpa only [mul_one, add_zero, zero_add] using collarTurn_add_nat k hr 0 m
  have he : F (1, 1) = collarTurn k hr 0 := by
    change collarTurn k hr ((m : ℝ) * 1 + 1) = collarTurn k hr 0
    simpa only [mul_one, zero_add, Nat.cast_add, Nat.cast_one] using
      collarTurn_add_nat k hr 0 (m + 1)
  have e₀ : ((peripheralSquareHorizontal 0).map F.continuous).cast hs.symm hm.symm =
      collarTurnPath k hr m := by
    apply Path.ext
    funext t
    change collarTurn k hr ((m : ℝ) * t.val + 0) = collarTurn k hr ((m : ℝ) * t.val)
    rw [add_zero]
  have e₁ : ((peripheralSquareVertical 1).map F.continuous).cast hm.symm he.symm =
      collarTurnPath k hr 1 := by
    apply Path.ext
    funext t
    change collarTurn k hr ((m : ℝ) * 1 + t.val) = collarTurn k hr (((1 : ℕ) : ℝ) * t.val)
    rw [Nat.cast_one, mul_one, one_mul, add_comm]
    exact collarTurn_add_nat k hr _ _
  have eD : (D.map F.continuous).cast hs.symm he.symm = collarTurnPath k hr (m + 1) := by
    apply Path.ext
    funext t
    change collarTurn k hr ((m : ℝ) * t.val + t.val) =
      collarTurn k hr (((m + 1 : ℕ) : ℝ) * t.val)
    congr 1
    push_cast
    ring
  have hh : ((peripheralSquareHorizontal 0).trans (peripheralSquareVertical 1)).Homotopic D :=
    ⟨peripheralSquarePathHomotopy _ _⟩
  have hs := (hh.map F).pathCast hs.symm he.symm
  rwa [Path.map_trans, Path.cast_trans _ _ _ hm.symm _, e₀, e₁, eD] at hs

open CategoryTheory in
private theorem collar_lasso_product {a : X} (p : Path o a) (c d : Path a a) :
    FundamentalGroup.fromPath ⟦p.trans ((c.trans d).trans p.symm)⟧ =
      FundamentalGroup.fromPath ⟦p.trans (d.trans p.symm)⟧ *
        FundamentalGroup.fromPath ⟦p.trans (c.trans p.symm)⟧ := by
  let P : FundamentalGroupoid.mk o ⟶ FundamentalGroupoid.mk a := ⟦p⟧
  let C : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk a := ⟦c⟧
  let D : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk a := ⟦d⟧
  apply End.ext
  change P ≫ (C ≫ D) ≫ Groupoid.inv P =
    (P ≫ C ≫ Groupoid.inv P) ≫ P ≫ D ≫ Groupoid.inv P
  simp only [Category.assoc]
  rw [← Category.assoc (Groupoid.inv P) P, Groupoid.inv_comp, Category.id_comp]

private theorem collar_lasso_power (k : Fin 17) (hr : 0 < (collarRadii k).1)
    {a : X} (p : Path o a) (ha : a = collarTurn k hr 0) (m : ℕ) :
    FundamentalGroup.fromPath ⟦p.trans (((collarTurnPath k hr m).cast ha ha).trans p.symm)⟧ =
      FundamentalGroup.fromPath ⟦p.trans (((collarTurnPath k hr 1).cast ha ha).trans p.symm)⟧ ^ m := by
  subst a
  induction m with
  | zero =>
    have he : (collarTurnPath k hr 0).cast rfl rfl = Path.refl (collarTurn k hr 0) := by
      apply Path.ext
      funext t
      change collarTurn k hr (((0 : ℕ) : ℝ) * t.val) = collarTurn k hr 0
      rw [Nat.cast_zero, zero_mul]
    rw [he, pow_zero]
    have h := (Path.Homotopic.refl p).hcomp (Path.Homotopic.refl_trans p.symm)
    rw [congrArg FundamentalGroup.fromPath (Quotient.sound h)]
    exact peripheral_stem_prefix_difference p p (Path.refl o)
      (Path.Homotopic.refl_trans p).symm
  | succ m ih =>
    have h := (collarTurnPath_succ k hr m).pathCast rfl rfl
    rw [Path.cast_trans] at h
    have h' := (Path.Homotopic.refl p).hcomp (h.hcomp (Path.Homotopic.refl p.symm))
    rw [← congrArg FundamentalGroup.fromPath (Quotient.sound h'), collar_lasso_product,
      ih, pow_succ']

set_option maxHeartbeats 400000 in
/-- The vertical approach records the powered positive circle, and the inner tail cancels.
Source: the boundary routes of the annular crossing square and the fixed-radius collar. -/
theorem powered_interval_radial_stem_difference_aux
    (k : Fin 17) (hfix : poweredIntervalCollarFixes k)
    {a z : X} (approach : Path o a) (circle : Path a a) (tail : Path a z)
    (hboundary : innerBoundary k approach circle)
    (htail : inClosedInnerCollar k tail)
    (hz : collarMap k hfix z = z) :
    FundamentalGroup.fromPath
      ⟦(((approach.trans tail).map (collarMap k hfix).continuous).cast
        (collarMap_base k hfix).symm hz.symm).trans (approach.trans tail).symm⟧ =
      FundamentalGroup.fromPath ⟦approach.trans (circle.trans approach.symm)⟧ ^
        markedRootPlumbingExponent k := by
  let c := centre k
  let r := collarRadii k
  let n := markedRootPlumbingExponent k
  have ha0 : (a : OnePoint ℂ) = ((c + (r.1 : ℂ) * Complex.I : ℂ) : OnePoint ℂ) := by
    simpa [circle.source] using hboundary.2 0
  have hr : 0 < r.1 := by
    have hm : (moving k).Nonempty := moving_nonempty k
    obtain ⟨j, hj⟩ := hm
    exact (norm_nonneg _).trans_lt ((collar_mark_gap k j).1 hj)
  have ha : a = collarTurn k hr 0 := by
    apply Subtype.ext
    simpa [collarTurn] using ha0
  have hc : (collarTurnPath k hr 1).cast ha ha = circle := by
    apply Path.ext
    funext t
    apply Subtype.ext
    change (collarTurn k hr (((1 : ℕ) : ℝ) * t.val) : OnePoint ℂ) = (circle t : OnePoint ℂ)
    rw [Nat.cast_one, one_mul]
    exact (hboundary.2 t).symm
  have hfixed (w : ℂ) (hw : ‖w - c‖ ≤ r.1) {x : X}
      (hx : (x : OnePoint ℂ) = (w : OnePoint ℂ)) : collarMap k hfix x = x := by
    apply Subtype.ext
    change supportedMotion c r n 1 (x : OnePoint ℂ) = (x : OnePoint ℂ)
    rw [hx]
    change (↑(Complex.exp (↑(((1 : ℝ) * n) * peripheralAnnulusAngle r.1 r.2
      ‖w + -c‖) * Complex.I) * (w + -c) + -(-c)) : OnePoint ℂ) = (w : OnePoint ℂ)
    simp only [one_mul, neg_neg, ← sub_eq_add_neg]
    rw [peripheral_annulus_angle_inner (collar_span k) hw]
    have he : Complex.exp (↑((n : ℝ) * (2 * Real.pi)) * Complex.I) = 1 := by
      rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul]
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, one_pow]
    rw [he, one_mul, sub_add_cancel]
  have hta (t : unitInterval) : collarMap k hfix (tail t) = tail t := by
    obtain ⟨w, hw, hw'⟩ := htail t
    exact hfixed w hw' hw
  have hea : collarMap k hfix a = a := by simpa only [tail.source] using hta 0
  have hav (v : unitInterval × unitInterval) :
      supportedMotion c r n v.1 (approach v.2 : OnePoint ℂ) ∉
        Set.range (centreCover referenceParameter).branch := by
    rcases hboundary.1 v.2 with h | ⟨y, hy, h⟩
    · rw [h]
      exact (centreInfinity referenceParameter).property
    · rw [h]
      let w := c + (y : ℂ) * Complex.I
      have hwn : ‖w - c‖ = y := by
        simp only [w, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hr.trans_le hy), Complex.norm_I, mul_one]
      change (approach v.2 : OnePoint ℂ) = (w : OnePoint ℂ) at h
      by_cases hyo : y ≤ r.2
      · let θ (d : ℝ) := ((v.1 : ℝ) * n) * peripheralAnnulusAngle r.1 r.2 d
        let w' := peripheralRadialMap θ (w + -c) + c
        have hn : ‖w' - c‖ = y := by
          change ‖peripheralRadialMap θ (w + -c) + c - c‖ = y
          rw [add_sub_cancel_right, peripheral_radial_norm, ← sub_eq_add_neg, hwn]
        have hi : r.1 ≤ ‖w' - c‖ := hn.symm ▸ hy
        have ho : ‖w' - c‖ ≤ r.2 := hn.symm ▸ hyo
        change ((peripheralRadialMap θ (w + -c) + -(-c) : ℂ) : OnePoint ℂ) ∉ _
        rw [neg_neg]
        exact collar_band_avoids k w' hi ho
      · have he : supportedMotion c r n v.1 (w : OnePoint ℂ) = (w : OnePoint ℂ) := by
          change (↑(Complex.exp (↑(((v.1 : ℝ) * n) * peripheralAnnulusAngle r.1 r.2
            ‖w + -c‖) * Complex.I) * (w + -c) + -(-c)) : OnePoint ℂ) = _
          simp only [neg_neg, ← sub_eq_add_neg]
          rw [hwn, peripheral_annulus_angle_outer (collar_span k) (le_of_not_ge hyo)]
          simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
            sub_add_cancel]
        rw [he, ← h]
        exact (approach v.2).property
  let F : C(unitInterval × unitInterval, X) :=
    ⟨fun v ↦ ⟨_, hav v⟩, ((jointContinuous c r n (collar_span k)).comp
      (continuous_fst.prodMk ((continuous_subtype_val.comp approach.continuous).comp
        continuous_snd))).subtype_mk _⟩
  let p := (approach.map (collarMap k hfix).continuous).cast
    (collarMap_base k hfix).symm hea.symm
  let d := (collarTurnPath k hr n).cast ha ha
  have hd : (approach.trans d).Homotopic p := by
    apply peripheral_fixed_start_square F approach p d
    · intro t
      apply Subtype.ext
      exact initial c r n _
    · intro t
      rfl
    · intro t
      apply Subtype.ext
      change supportedMotion c r n t (approach 0 : OnePoint ℂ) = (o : OnePoint ℂ)
      rw [approach.source]
      rfl
    · intro t
      apply Subtype.ext
      change supportedMotion c r n t (approach 1 : OnePoint ℂ) = _
      rw [approach.target, ha0]
      change (↑(Complex.exp (↑(((t : ℝ) * n) * peripheralAnnulusAngle r.1 r.2
        ‖(c + (r.1 : ℂ) * Complex.I) + -c‖) * Complex.I) *
          ((c + (r.1 : ℂ) * Complex.I) + -c) + -(-c)) : OnePoint ℂ) =
        (collarTurn k hr ((n : ℝ) * t.val) : OnePoint ℂ)
      simp only [← sub_eq_add_neg, add_sub_cancel_left, neg_neg, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr, Complex.norm_I, mul_one]
      rw [peripheral_annulus_angle_inner (collar_span k) le_rfl]
      dsimp only [collarTurn]
      rw [add_comm c, mul_comm (t : ℝ)]
  have hmap :
      (((approach.trans tail).map (collarMap k hfix).continuous).cast
        (collarMap_base k hfix).symm hz.symm) = p.trans tail := by
    rw [Path.map_trans, Path.cast_trans _ _ _ hea.symm _]
    rw [peripheral_path_map_fixed _ hea hz tail hta]
  rw [hmap]
  have h := peripheral_crossing_extended_stem_difference (Path.refl o) approach p tail d hd
  have hleft := Path.Homotopic.refl_trans p
  have hright := Path.Homotopic.refl_trans approach
  have e₀ := congrArg FundamentalGroup.fromPath (Quotient.sound
    ((hleft.hcomp (Path.Homotopic.refl tail)).hcomp
      ((hright.hcomp (Path.Homotopic.refl tail)).symm₂)))
  have e₁ := congrArg FundamentalGroup.fromPath (Quotient.sound
    (hright.hcomp ((Path.Homotopic.refl d).hcomp hright.symm₂)))
  exact e₀.symm.trans (h.trans (e₁.trans ((collar_lasso_power k hr approach ha n).trans
    (congrArg (fun l : Path a a ↦
      FundamentalGroup.fromPath ⟦approach.trans (l.trans approach.symm)⟧ ^ n) hc))))

#print axioms powered_interval_radial_stem_difference_aux

theorem powered_interval_interior_stem_aux
    (k : Fin 17) (hfix : poweredIntervalCollarFixes k) {z : X} (stem : Path o z)
    (hupper : upperStem stem)
    (hinner : insideInnerCollar k z)
    (hz : collarMap k hfix z = z) :
    ∃ (a : X) (approach : Path o a) (circle : Path a a),
      innerBoundary k approach circle ∧
      FundamentalGroup.fromPath
        ⟦((stem.map (collarMap k hfix).continuous).cast
          (collarMap_base k hfix).symm hz.symm).trans stem.symm⟧ =
        FundamentalGroup.fromPath ⟦approach.trans (circle.trans approach.symm)⟧ ^
          markedRootPlumbingExponent k := by
  obtain ⟨a, approach, circle, tail, hboundary, htail, hstem⟩ :=
    powered_interval_upper_radial_stem_aux k stem hupper hinner
  refine ⟨a, approach, circle, hboundary, ?_⟩
  have hmapped := (hstem.map ⟨collarMap k hfix, (collarMap k hfix).continuous⟩).pathCast
    (collarMap_base k hfix).symm hz.symm
  exact (congrArg FundamentalGroup.fromPath (Quotient.sound (hmapped.hcomp hstem.symm₂))).trans
    (powered_interval_radial_stem_difference_aux k hfix approach circle tail hboundary htail hz)

#print axioms powered_interval_interior_stem_aux

/-- The cut indexed by `i` goes from infinity through the real gap immediately
before label `i` and back to infinity.
Source: `peripheral_standard_gap_boundary_comparison`, upper and lower cut slices. -/
def poweredGapCut (i : Fin 20) (p : Path o o) : Prop :=
  let coord := fun j : Fin 20 ↦ (MarkedFullBaseChart.position referenceParameter j).re
  (∃ x : ℝ,
    (p ⟨1 / 2, by norm_num, by norm_num⟩ : OnePoint ℂ) = ((x : ℂ) : OnePoint ℂ) ∧
    (∀ j : Fin 20, j < i → coord j < x) ∧
    (∀ j : Fin 20, i ≤ j → x < coord j)) ∧
  (∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 →
    (p t : OnePoint ℂ) = OnePoint.infty ∨
      ∃ z : ℂ, (p t : OnePoint ℂ) = (z : OnePoint ℂ) ∧ 0 ≤ z.im) ∧
  (∀ t : unitInterval, 1 / 2 ≤ (t : ℝ) →
    (p t : OnePoint ℂ) = OnePoint.infty ∨
      ∃ z : ℂ, (p t : OnePoint ℂ) = (z : OnePoint ℂ) ∧ z.im ≤ 0)

-- The first collar uses the gaps before label zero and after label seven.
example :
    Fin.ofNat 20 (plumbingLeft 0 - 1) = (0 : Fin 20) ∧
    Fin.ofNat 20 (plumbingRight 0 - 1) = (7 : Fin 20) ∧
    Fin.ofNat 20 (plumbingRight 0) = (8 : Fin 20) := by
  decide +kernel

set_option maxHeartbeats 400000 in
private theorem collar_left_right_gaps (k : Fin 17) :
    let coord := fun j : Fin 20 ↦ (MarkedFullBaseChart.position referenceParameter j).re
    let c := (centre k).re
    let r := (collarRadii k).1
    let l := Fin.ofNat 20 (plumbingLeft k - 1)
    let u := Fin.ofNat 20 (plumbingRight k)
    (∀ j, j < l → coord j < c - r) ∧
    (∀ j, l ≤ j → c - r < coord j) ∧
    (∀ j, j < u → coord j < c + r) ∧
    (∀ j, u ≤ j → c + r < coord j) := by
  let coord := fun j : Fin 20 ↦ (MarkedFullBaseChart.position referenceParameter j).re
  let c := (centre k).re
  let r := (collarRadii k).1
  let l := Fin.ofNat 20 (plumbingLeft k - 1)
  let u := Fin.ofNat 20 (plumbingRight k)
  have hmem : ∀ k : Fin 17, ∀ j : Fin 20,
      k ∈ plumbingChain j ↔
        Fin.ofNat 20 (plumbingLeft k - 1) ≤ j ∧ j < Fin.ofNat 20 (plumbingRight k) := by
    decide +kernel
  have hend : ∀ k : Fin 17, ∃ j : Fin 20,
      Fin.ofNat 20 (plumbingLeft k - 1) ≤ j ∧ j < Fin.ofNat 20 (plumbingRight k) := by
    decide +kernel
  obtain ⟨m, hml, hmu⟩ := hend k
  have hd (j : Fin 20) :
      ‖MarkedFullBaseChart.position referenceParameter j - centre k‖ = |coord j - c| := by
    have hi : (MarkedFullBaseChart.position referenceParameter j - centre k).im = 0 := by
      rw [Complex.sub_im, referencePosition_eq_real, Complex.ofReal_im, centre_im, sub_zero]
    have he : (((coord j - c : ℝ)) : ℂ) =
        MarkedFullBaseChart.position referenceParameter j - centre k :=
      Complex.ext (by simp only [Complex.ofReal_re, Complex.sub_re, coord, c])
        (by rw [Complex.ofReal_im, hi])
    rw [← he, Complex.norm_real, Real.norm_eq_abs]
  have hl (j : Fin 20) (hj : l ≤ j) (hu : j < u) :
      c - r < coord j ∧ coord j < c + r := by
    have hm := (collar_mark_gap k j).1
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem k j).2 ⟨hj, hu⟩⟩)
    rw [hd] at hm
    obtain ⟨ha, hb⟩ := abs_lt.mp hm
    change c - r < coord j ∧ coord j < c + r
    change -r < coord j - c at ha
    change coord j - c < r at hb
    constructor <;> linarith
  have houter (j : Fin 20) (hj : ¬ (l ≤ j ∧ j < u)) :
      r < |coord j - c| := by
    have hm := (collar_mark_gap k j).2 (by
      intro hm
      exact hj ((hmem k j).1 ((Finset.mem_filter.mp hm).2)))
    rw [hd] at hm
    have hR := (varyingRadii_bounds k 1).2.1
    have he : varyingRadii k 1 = collarRadii k := by simp [varyingRadii]
    rw [he] at hR
    exact hR.trans hm
  have hm := hl m hml hmu
  have hleft (j : Fin 20) (hj : j < l) : coord j < c - r := by
    have hc : coord j < coord m := reference_knots_strictMono (hj.trans_le hml)
    have ho := houter j (fun h ↦ (not_le_of_gt hj) h.1)
    rcases le_or_gt 0 (coord j - c) with h | h
    · rw [abs_of_nonneg h] at ho
      linarith [hm.2]
    · rw [abs_of_neg h] at ho
      linarith
  have hright (j : Fin 20) (hj : u ≤ j) : c + r < coord j := by
    have hc : coord m < coord j := reference_knots_strictMono (hmu.trans_le hj)
    have ho := houter j (fun h ↦ (not_lt_of_ge hj) h.2)
    rcases le_or_gt 0 (coord j - c) with h | h
    · rw [abs_of_nonneg h] at ho
      linarith
    · rw [abs_of_neg h] at ho
      linarith [hm.1]
  refine ⟨hleft, ?_, ?_, hright⟩
  · intro j hj
    by_cases hu : j < u
    · exact (hl j hj hu).1
    · have hc : coord m < coord j := reference_knots_strictMono (hmu.trans_le (le_of_not_gt hu))
      linarith [hm.1]
  · intro j hj
    by_cases hj' : l ≤ j
    · exact (hl j hj' hj).2
    · have hc : coord j < coord m := reference_knots_strictMono ((lt_of_not_ge hj').trans_le hml)
      linarith [hm.2]

example :
    let coord := fun j : Fin 20 ↦ (MarkedFullBaseChart.position referenceParameter j).re
    let c := (centre 0).re
    let r := (collarRadii 0).1
    c - r < coord 0 ∧ coord 7 < c + r ∧ c + r < coord 8 := by
  obtain ⟨_, hl, hu, hr⟩ := collar_left_right_gaps 0
  exact ⟨hl 0 (by decide), hu 7 (by decide), hr 8 (by decide)⟩

private theorem powered_gap_slices (i : Fin 20) (p : Path o o) (hp : poweredGapCut i p) :
    (∀ t, 0 ≤ poweredHeight (peripheralPathSlice p 0 ⟨1 / 2, by norm_num⟩ t)) ∧
    (∀ t, poweredHeight (peripheralPathSlice p ⟨1 / 2, by norm_num⟩ 1 t) ≤ 0) := by
  constructor
  · intro t
    let u := Set.Icc.convexComb (0 : unitInterval) ⟨1 / 2, by norm_num⟩ t
    change 0 ≤ poweredHeight (p u)
    have hu : (u : ℝ) ≤ 1 / 2 := by
      change ((Set.Icc.convexComb (0 : unitInterval) ⟨1 / 2, by norm_num⟩ t : unitInterval) : ℝ) ≤ _
      simp only [Set.Icc.coe_convexComb, Set.Icc.coe_zero, smul_eq_mul, mul_zero, zero_add]
      linarith [t.property.2]
    rcases hp.2.1 u hu with h | ⟨z, h, hz⟩
    · rw [poweredHeight, h]
      exact le_rfl
    · rw [poweredHeight, h]
      exact hz
  · intro t
    let u := Set.Icc.convexComb (⟨1 / 2, by norm_num⟩ : unitInterval) 1 t
    change poweredHeight (p u) ≤ 0
    have hu : 1 / 2 ≤ (u : ℝ) := by
      change _ ≤ ((Set.Icc.convexComb (⟨1 / 2, by norm_num⟩ : unitInterval) 1 t : unitInterval) : ℝ)
      simp only [Set.Icc.coe_convexComb, Set.Icc.coe_one, smul_eq_mul, mul_one]
      linarith [t.property.1]
    rcases hp.2.2 u hu with h | ⟨z, h, hz⟩
    · rw [poweredHeight, h]
      exact le_rfl
    · rw [poweredHeight, h]
      exact hz

private def poweredRealConnector {a b : X} (x y : ℝ)
    (ha : (a : OnePoint ℂ) = ((x : ℂ) : OnePoint ℂ))
    (hb : (b : OnePoint ℂ) = ((y : ℂ) : OnePoint ℂ))
    (hav : ∀ t : unitInterval, (((((1 - (t : ℝ)) * x + (t : ℝ) * y : ℝ) : ℂ)) :
      OnePoint ℂ) ∉ Set.range (centreCover referenceParameter).branch) : Path a b where
  toFun t := ⟨_, hav t⟩
  continuous_toFun := (OnePoint.continuous_coe.comp (by fun_prop)).subtype_mk _
  source' := Subtype.ext (by simp [ha])
  target' := Subtype.ext (by simp [hb])

private theorem real_connector_avoids (i : Fin 20) (x y : ℝ)
    (hx₁ : ∀ j : Fin 20, j < i → (MarkedFullBaseChart.position referenceParameter j).re < x)
    (hx₂ : ∀ j : Fin 20, i ≤ j → x < (MarkedFullBaseChart.position referenceParameter j).re)
    (hy₁ : ∀ j : Fin 20, j < i → (MarkedFullBaseChart.position referenceParameter j).re < y)
    (hy₂ : ∀ j : Fin 20, i ≤ j → y < (MarkedFullBaseChart.position referenceParameter j).re)
    (t : unitInterval) :
    (((((1 - (t : ℝ)) * x + (t : ℝ) * y : ℝ) : ℂ)) : OnePoint ℂ) ∉
      Set.range (centreCover referenceParameter).branch := by
  rintro ⟨j, hj⟩
  rw [congrFun (MarkedFullBaseGlobalSheet.centre_branch referenceParameter) j] at hj
  have he := congrArg Complex.re (OnePoint.coe_injective hj)
  rw [Complex.ofReal_re] at he
  rcases lt_or_ge j i with h | h
  · have hmin := lt_min (hx₁ j h) (hy₁ j h)
    have hbound : min x y ≤ (1 - (t : ℝ)) * x + (t : ℝ) * y := by
      nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr (min_le_left x y)),
        mul_nonneg t.property.1 (sub_nonneg.mpr (min_le_right x y))]
    linarith
  · have hmax := max_lt (hx₂ j h) (hy₂ j h)
    have hbound : (1 - (t : ℝ)) * x + (t : ℝ) * y ≤ max x y := by
      nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr (le_max_left x y)),
        mul_nonneg t.property.1 (sub_nonneg.mpr (le_max_right x y))]
    linarith

set_option maxHeartbeats 400000 in
private theorem powered_circle_slice_cut_bigon {a : X} (q : Path o a) (circle : Path a a)
    (hq : ∀ t, 0 ≤ poweredHeight (q t))
    (hs :
      (∀ t, 0 ≤ poweredHeight (peripheralPathSlice circle 0 ⟨1 / 4, by norm_num⟩ t)) ∧
      (∀ t, poweredHeight
        (peripheralPathSlice circle ⟨1 / 4, by norm_num⟩ ⟨3 / 4, by norm_num⟩ t) ≤ 0) ∧
      (∀ t, 0 ≤ poweredHeight (peripheralPathSlice circle ⟨3 / 4, by norm_num⟩ 1 t)))
    (i j : Fin 20) (pL pR : Path o o) (hL : poweredGapCut i pL) (hR : poweredGapCut j pR)
    (left : Path (pL ⟨1 / 2, by norm_num⟩) (circle ⟨1 / 4, by norm_num⟩))
    (right : Path (pR ⟨1 / 2, by norm_num⟩) (circle ⟨3 / 4, by norm_num⟩))
    (hl : ∀ t, poweredHeight (left t) = 0) (hRt : ∀ t, poweredHeight (right t) = 0) :
    (q.trans (circle.trans q.symm)).Homotopic (pL.trans pR.symm) := by
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  let first : unitInterval := ⟨1 / 4, by norm_num⟩
  let last : unitInterval := ⟨3 / 4, by norm_num⟩
  let α := (peripheralPathSlice pL 0 half).cast pL.source.symm rfl
  let β := (peripheralPathSlice pL half 1).cast rfl pL.target.symm
  let γ := (peripheralPathSlice pR 0 half).cast pR.source.symm rfl
  let δ := (peripheralPathSlice pR half 1).cast rfl pR.target.symm
  let U := (peripheralPathSlice circle 0 first).cast circle.source.symm rfl
  let V := peripheralPathSlice circle first last
  let W := (peripheralPathSlice circle last 1).cast rfl circle.target.symm
  have hα : ∀ t, 0 ≤ poweredHeight (α t) := (powered_gap_slices i pL hL).1
  have hβ : ∀ t, poweredHeight (β t) ≤ 0 := (powered_gap_slices i pL hL).2
  have hγ : ∀ t, 0 ≤ poweredHeight (γ t) := (powered_gap_slices j pR hR).1
  have hδ : ∀ t, poweredHeight (δ t) ≤ 0 := (powered_gap_slices j pR hR).2
  have hU : ∀ t, 0 ≤ poweredHeight (U t) := hs.1
  have hV : ∀ t, poweredHeight (V t) ≤ 0 := hs.2.1
  have hW : ∀ t, 0 ≤ poweredHeight (W t) := hs.2.2
  have hleft : (α.trans left).Homotopic (q.trans U) := by
    apply powered_height_paths_homotopic _ _ 1 one_ne_zero <;> simp only [one_mul]
    · exact peripheral_path_region_trans (fun z ↦ 0 ≤ poweredHeight z) _ _
        hα (fun t ↦ (hl t).ge)
    · exact peripheral_path_region_trans (fun z ↦ 0 ≤ poweredHeight z) _ _ hq hU
  have hright : (γ.trans right).Homotopic (q.trans W.symm) := by
    apply powered_height_paths_homotopic _ _ 1 one_ne_zero <;> simp only [one_mul]
    · exact peripheral_path_region_trans (fun z ↦ 0 ≤ poweredHeight z) _ _
        hγ (fun t ↦ (hRt t).ge)
    · exact peripheral_path_region_trans (fun z ↦ 0 ≤ poweredHeight z) _ _
        hq (fun t ↦ hW (unitInterval.symm t))
  have hlower : (((left.symm.trans β).trans δ.symm).trans right).Homotopic V := by
    apply powered_height_paths_homotopic _ _ (-1) (by norm_num)
    · simp only [neg_one_mul, neg_nonneg]
      let P := fun z ↦ poweredHeight z ≤ 0
      apply peripheral_path_region_trans P _ _ _ (fun t ↦ (hRt t).le)
      apply peripheral_path_region_trans P _ _ _ (fun t ↦ hδ (unitInterval.symm t))
      exact peripheral_path_region_trans P _ _ (fun t ↦ (hl (unitInterval.symm t)).le) hβ
    · simpa only [neg_one_mul, neg_nonneg] using hV
  have h := peripheral_boundary_bigon α β γ δ left right q U V W hleft hlower hright
  have hcircle : (U.trans (V.trans W)).Homotopic circle :=
    peripheral_path_three_slices circle first last
  have hsource := (Path.Homotopic.refl q).hcomp
    (hcircle.hcomp (Path.Homotopic.refl q.symm))
  have htarget : ((α.trans β).trans (γ.trans δ).symm).Homotopic (pL.trans pR.symm) :=
    (peripheral_path_two_slices pL half).hcomp (peripheral_path_two_slices pR half).symm₂
  exact hsource.symm.trans (h.trans htarget)

set_option maxHeartbeats 400000 in
private theorem powered_circle_cut_bigon {a : X} (q : Path o a) (circle : Path a a)
    (hq : ∀ t, 0 ≤ poweredHeight (q t)) (r : ℝ) (hr : 0 ≤ r)
    (hc : ∀ t, poweredHeight (circle t) = r * Real.cos ((t : ℝ) * (2 * Real.pi)))
    (i j : Fin 20) (pL pR : Path o o) (hL : poweredGapCut i pL) (hR : poweredGapCut j pR)
    (left : Path (pL ⟨1 / 2, by norm_num⟩) (circle ⟨1 / 4, by norm_num⟩))
    (right : Path (pR ⟨1 / 2, by norm_num⟩) (circle ⟨3 / 4, by norm_num⟩))
    (hl : ∀ t, poweredHeight (left t) = 0) (hRt : ∀ t, poweredHeight (right t) = 0) :
    (q.trans (circle.trans q.symm)).Homotopic (pL.trans pR.symm) :=
  powered_circle_slice_cut_bigon q circle hq
    (peripheral_circle_slice_regions circle poweredHeight r hr hc) i j pL pR hL hR
    left right hl hRt

-- Powered label zero comes from finite slit index 18. Inversion reverses
-- the real order, so the first quarter crosses the gap before powered label zero.
example :
    (finiteSlitCirclePoint 18 (1 / 400) ⟨1 / 4, by norm_num⟩).re =
      -1 / 19 + 1 / 400 ∧
    (finiteSlitCirclePoint 18 (1 / 400) ⟨3 / 4, by norm_num⟩).re =
      -1 / 19 - 1 / 400 ∧
    (-1 / 18 : ℝ) < -1 / 19 - 1 / 400 ∧ -1 / 19 + 1 / 400 < (0 : ℝ) := by
  have h₁ : (↑((1 / 4 : ℝ) * (2 * Real.pi)) : ℂ) * Complex.I =
      (Real.pi : ℂ) / 2 * Complex.I := by
    push_cast
    ring
  have h₃ : (↑((3 / 4 : ℝ) * (2 * Real.pi)) : ℂ) * Complex.I =
      (Real.pi : ℂ) * Complex.I + (Real.pi : ℂ) / 2 * Complex.I := by
    push_cast
    ring
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · change (AppendixAffineCut.slitPoint 18 +
      Complex.exp (↑((1 / 4 : ℝ) * (2 * Real.pi)) * Complex.I) *
        (-(↑(1 / 400 : ℝ) : ℂ) * Complex.I)).re = _
    rw [h₁, Complex.exp_pi_div_two_mul_I]
    rw [appendixSlitPoint_ofReal]
    norm_num [Complex.add_re, Complex.mul_re, Complex.mul_im]
  · change (AppendixAffineCut.slitPoint 18 +
      Complex.exp (↑((3 / 4 : ℝ) * (2 * Real.pi)) * Complex.I) *
        (-(↑(1 / 400 : ℝ) : ℂ) * Complex.I)).re = _
    rw [h₃, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I,
      neg_one_mul, appendixSlitPoint_ofReal]
    norm_num [Complex.add_re, Complex.mul_re, Complex.mul_im]

-- Before the increasing real chart, the two crossings straddle label zero.
example :
    (19 + (-1 / 19 + 1 / 400 : ℝ)⁻¹) < 0 ∧
    0 < (19 + (-1 / 19 - 1 / 400 : ℝ)⁻¹) ∧
    (19 + (-1 / 19 - 1 / 400 : ℝ)⁻¹) < 1 := by
  norm_num

-- In the inverse coordinate the cut starts and ends at zero, meeting
-- the real line at 1/4. Inverting and translating puts that waist at x.
private def cutParameter (t : unitInterval) : ℂ :=
  ⟨(t : ℝ) * (1 - (t : ℝ)), (t : ℝ) * (1 - (t : ℝ)) * (2 * (t : ℝ) - 1)⟩

set_option maxHeartbeats 400000 in
private theorem powered_gap_cut_exists (i : Fin 20) (x : ℝ)
    (hl : ∀ j : Fin 20, j < i →
      (MarkedFullBaseChart.position referenceParameter j).re < x)
    (hr : ∀ j : Fin 20, i ≤ j →
      x < (MarkedFullBaseChart.position referenceParameter j).re) :
    ∃ p : Path o o, poweredGapCut i p := by
  let e := b4cov_sphInvHomeo.trans (Homeomorph.addRight ((x - 4 : ℝ) : ℂ)).onePointCongr
  let f (t : unitInterval) := e (cutParameter t : OnePoint ℂ)
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  have hzero (t : unitInterval) (ht : cutParameter t = 0) : f t = OnePoint.infty := by
    change (Homeomorph.addRight ((x - 4 : ℝ) : ℂ)).onePointCongr
      (b4cov_sphInv (cutParameter t : OnePoint ℂ)) = _
    rw [ht, b4cov_sphInv_zero]
    rfl
  have hfinite (t : unitInterval) (ht : cutParameter t ≠ 0) :
      f t = ((cutParameter t)⁻¹ + ((x - 4 : ℝ) : ℂ) : ℂ) := by
    change (Homeomorph.addRight ((x - 4 : ℝ) : ℂ)).onePointCongr
      (b4cov_sphInv (cutParameter t : OnePoint ℂ)) = _
    rw [b4cov_sphInv_coe ht]
    rfl
  have hhalf : f half = ((x : ℂ) : OnePoint ℂ) := by
    have hp : cutParameter half = ((1 / 4 : ℝ) : ℂ) := by
      apply Complex.ext <;> norm_num [cutParameter, half]
    rw [hfinite half (by rw [hp]; norm_num), hp, ← Complex.ofReal_inv, ← Complex.ofReal_add]
    have hx : (1 / 4 : ℝ)⁻¹ + (x - 4) = x := by ring
    rw [hx]
  have him (t : unitInterval) :
      ((cutParameter t)⁻¹ + ((x - 4 : ℝ) : ℂ)).im =
        -((t : ℝ) * (1 - (t : ℝ))) * (2 * (t : ℝ) - 1) / Complex.normSq (cutParameter t) := by
    rw [Complex.add_im, Complex.ofReal_im, add_zero, Complex.inv_im]
    change -((t : ℝ) * (1 - (t : ℝ)) * (2 * (t : ℝ) - 1)) / _ = _
    rw [neg_mul]
  have hav (t : unitInterval) : f t ∉ Set.range (centreCover referenceParameter).branch := by
    rintro ⟨j, hj⟩
    rw [congrFun (MarkedFullBaseGlobalSheet.centre_branch referenceParameter) j] at hj
    by_cases ht : cutParameter t = 0
    · rw [hzero t ht] at hj
      exact OnePoint.coe_ne_infty _ hj
    rw [hfinite t ht] at hj
    have himzero := congrArg Complex.im (OnePoint.coe_injective hj)
    rw [referencePosition_eq_real, Complex.ofReal_im, him] at himzero
    have hnum := (div_eq_zero_iff.mp himzero.symm).resolve_right (Complex.normSq_pos.mpr ht).ne'
    have hpos : (t : ℝ) * (1 - (t : ℝ)) ≠ 0 := by
      intro h
      apply ht
      apply Complex.ext <;> simp [cutParameter, h]
    have hth : t = half := Subtype.ext (by
      change (t : ℝ) = 1 / 2
      have hn := (mul_eq_zero.mp hnum).resolve_left (neg_ne_zero.mpr hpos)
      linarith)
    have hjx := congrArg Complex.re (OnePoint.coe_injective (show
        (MarkedFullBaseChart.position referenceParameter j : OnePoint ℂ) =
          ((x : ℂ) : OnePoint ℂ) by
      rw [← hhalf, ← hth, hfinite t ht]
      exact hj))
    rw [Complex.ofReal_re] at hjx
    rcases lt_or_ge j i with hj | hj
    · exact (hl j hj).ne hjx
    · exact (hr j hj).ne hjx.symm
  have hcontinuous : Continuous cutParameter := by
    have hformula : cutParameter = fun t : unitInterval ↦
        ((↑t * (1 - ↑t) : ℝ) : ℂ) +
          ((↑t * (1 - ↑t) * (2 * ↑t - 1) : ℝ) : ℂ) * Complex.I := by
      funext t
      apply Complex.ext <;> simp [cutParameter, Complex.mul_re, Complex.mul_im]
    rw [hformula]
    fun_prop
  let p : Path o o :=
    { toFun := fun t ↦ ⟨f t, hav t⟩
      continuous_toFun := (e.continuous.comp
        (OnePoint.continuous_coe.comp hcontinuous)).subtype_mk _
      source' := Subtype.ext (hzero 0 (by apply Complex.ext <;> norm_num [cutParameter]))
      target' := Subtype.ext (hzero 1 (by apply Complex.ext <;> norm_num [cutParameter])) }
  refine ⟨p, ⟨x, hhalf, hl, hr⟩, ?_, ?_⟩
  · intro t ht
    by_cases hz : cutParameter t = 0
    · exact Or.inl (hzero t hz)
    refine Or.inr ⟨_, hfinite t hz, ?_⟩
    rw [him]
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr (mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)))
      (by linarith)) (Complex.normSq_nonneg _)
  · intro t ht
    by_cases hz : cutParameter t = 0
    · exact Or.inl (hzero t hz)
    refine Or.inr ⟨_, hfinite t hz, ?_⟩
    rw [him]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)))
      (by linarith)) (Complex.normSq_nonneg _)

-- The first collar's left crossing supplies a cut before the actual label zero.
example : ∃ p : Path o o, poweredGapCut 0 p := by
  obtain ⟨hl, hr, _, _⟩ := collar_left_right_gaps 0
  have hlabel : Fin.ofNat 20 (plumbingLeft 0 - 1) = (0 : Fin 20) := by decide +kernel
  rw [hlabel] at hl hr
  exact powered_gap_cut_exists 0 _ hl hr

private theorem powered_gap_cut_at_label (i : Fin 20) :
    ∃ p : Path o o, poweredGapCut i p := by
  let x (j : Fin 20) := (MarkedFullBaseChart.position referenceParameter j).re
  have hmono : StrictMono x := reference_knots_strictMono
  refine Fin.cases ?_ (fun j : Fin 19 ↦ ?_) i
  · apply powered_gap_cut_exists 0 (x 0 - 1)
    · intro j hj
      exact (not_lt_of_ge (Fin.zero_le j) hj).elim
    · intro j hj
      exact (sub_lt_self _ zero_lt_one).trans_le (hmono.monotone hj)
  · apply powered_gap_cut_exists j.succ ((x j.castSucc + x j.succ) / 2)
    · intro k hk
      have hk' : k ≤ j.castSucc := by
        change k.val < j.val + 1 at hk
        exact Nat.le_of_lt_succ hk
      have hlt := hmono (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
      have hle := hmono.monotone hk'
      change x k < _
      linarith
    · intro k hk
      have hlt := hmono (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
      have hle := hmono.monotone hk
      change _ < x k
      linarith

-- Label zero and its successor supply the two cuts for the first finite lasso.
example : ∃ p q : Path o o, poweredGapCut 0 p ∧ poweredGapCut 1 q := by
  obtain ⟨p, hp⟩ := powered_gap_cut_at_label 0
  obtain ⟨q, hq⟩ := powered_gap_cut_at_label 1
  exact ⟨p, q, hp, hq⟩

private theorem slitToPowered_coe (z : ↥(Set.range AppendixAffineCut.slitBranch)ᶜ)
    (w : ℂ) (hw : (z : OnePoint ℂ) = (w : OnePoint ℂ)) (hn : w ≠ 0) :
    (slitToPowered z : OnePoint ℂ) =
      ((⟨poweredReferenceRealChart (w⁻¹ + 19).re, (w⁻¹ + 19).im⟩ : ℂ) : OnePoint ℂ) := by
  change poweredReferenceSphereChart (referenceInversion.symm (z : OnePoint ℂ)) = _
  rw [hw]
  have h : referenceInversion.symm (w : OnePoint ℂ) = ((w⁻¹ + 19 : ℂ) : OnePoint ℂ) := by
    change (Homeomorph.addRight (-19 : ℂ)).onePointCongr.symm
      (b4cov_sphInv (w : OnePoint ℂ)) = _
    rw [b4cov_sphInv_coe hn]
    change ((w⁻¹ + -(-19) : ℂ) : OnePoint ℂ) = _
    rw [neg_neg]
  rw [h]
  rfl

private theorem appendix_crossing_bounds (d : ℝ) (hd : 1 ≤ d) (hD : d ≤ 19) :
    19 - d - 1 < 19 + (-1 / d + 1 / 400)⁻¹ ∧
    19 + (-1 / d + 1 / 400)⁻¹ < 19 - d ∧
    19 - d < 19 + (-1 / d - 1 / 400)⁻¹ ∧
    19 + (-1 / d - 1 / 400)⁻¹ < 19 - d + 1 := by
  have hp : 0 < 400 - d := by linarith
  have hm : 0 < 400 + d := by linarith
  have hn : 0 < d := by linarith
  have hsq : d * d ≤ 361 := by nlinarith [mul_nonneg (sub_nonneg.mpr hD) (show 0 ≤ 19 + d by linarith)]
  have hl : (-1 / d + 1 / 400)⁻¹ = -d - d * d / (400 - d) := by
    have h : (-1 / d + 1 / 400) = -(400 - d) / (400 * d) := by
      field_simp [hn.ne'] <;> ring
    rw [h, inv_div]
    field_simp [hp.ne', hm.ne'] <;> ring
  have hr : (-1 / d - 1 / 400)⁻¹ = -d + d * d / (400 + d) := by
    have h : (-1 / d - 1 / 400) = -(400 + d) / (400 * d) := by
      field_simp [hn.ne'] <;> ring
    rw [h, inv_div]
    field_simp [hp.ne', hm.ne'] <;> ring
  rw [hl, hr]
  have h₁ := (div_lt_iff₀ hp).2 (show d * d < 1 * (400 - d) by linarith)
  have h₂ := div_pos (mul_pos hn hn) hp
  have h₃ := div_pos (mul_pos hn hn) hm
  have h₄ := (div_lt_iff₀ hm).2 (show d * d < 1 * (400 + d) by linarith)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

set_option maxHeartbeats 400000 in
private theorem powered_finite_lasso_cut_bigon
    (cuts : Fin 20 → Path o o) (hcuts : ∀ i, poweredGapCut i (cuts i)) (j : Fin 19) :
    (poweredReferenceAppendixPath j.castSucc).Homotopic
      ((cuts j.castSucc).trans (cuts j.succ).symm) := by
  obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr (show j.castSucc.rev ≠ 0 by
    intro h
    have hval := congrArg Fin.val h
    change 20 - (j.val + 1) = 0 at hval
    omega)
  let L := appendixFiniteSlitLasso i
  let q := (L.stem.map slitToPowered.continuous).cast slitToPowered_base.symm rfl
  let circle := L.circle.map slitToPowered.continuous
  have hpath : poweredReferenceAppendixPath j.castSucc = q.trans (circle.trans q.symm) := by
    calc
      poweredReferenceAppendixPath j.castSucc =
          ((L.stem.trans (L.circle.trans L.stem.symm)).map slitToPowered.continuous).cast
            slitToPowered_base.symm slitToPowered_base.symm := by
        unfold poweredReferenceAppendixPath appendixSourceLoop appendixSlitLoop
        simp only [← hi, Fin.cases_succ, appendixFiniteSlitLoop, PeripheralLasso.loop]
        apply Path.ext
        funext t
        rfl
      _ = _ := by
        rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
        rfl
  rw [hpath]
  have hq (t : unitInterval) : 0 ≤ poweredHeight (q t) := by
    rcases eq_or_lt_of_le t.property.1 with ht | ht
    · rw [show t = 0 from Subtype.ext ht.symm, q.source]
      exact le_rfl
    · let w := (t : ℝ) • finiteSlitCirclePoint i (1 / 400) 0
      have hw : w.im < 0 := by
        rw [Complex.smul_im]
        exact mul_neg_of_pos_of_neg ht (finiteSlitCirclePoint_start_im i _ (by norm_num))
      obtain ⟨v, hv, hp⟩ := slitToPowered_lower w hw
      have h : ((q t : X) : OnePoint ℂ) = (v : OnePoint ℂ) := hv
      rw [poweredHeight, h]
      exact hp.le
  let d : ℝ := (i.val : ℝ) + 1
  have hd : 1 ≤ d := le_add_of_nonneg_left (Nat.cast_nonneg i.val)
  have hD : d ≤ 19 := by
    have h : i.val + 1 ≤ 19 := by omega
    change (i.val : ℝ) + 1 ≤ 19
    exact_mod_cast h
  have hlabel : 19 - d = (j.val : ℝ) := by
    have h := congrArg Fin.val hi
    change i.val + 1 = 20 - (j.val + 1) at h
    have h' : i.val + 1 + j.val = 19 := by omega
    have h'' : (i.val : ℝ) + 1 + j.val = 19 := by exact_mod_cast h'
    dsimp only [d]
    linarith
  let w (t : unitInterval) := finiteSlitCirclePoint i (1 / 400) t
  have hslit : AppendixAffineCut.slitPoint i = ((-1 / d : ℝ) : ℂ) :=
    appendixSlitPoint_ofReal i
  have hn (t : unitInterval) : w t ≠ 0 := by
    intro hw
    have hnorm := finiteSlitCirclePoint_norm i (1 / 400) (by norm_num) t
    change ‖w t - AppendixAffineCut.slitPoint i‖ = _ at hnorm
    rw [hw, zero_sub, norm_neg, hslit, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (div_neg_of_neg_of_pos (by norm_num) (by linarith))] at hnorm
    have he : (-1 : ℝ) / d = -(1 / d) := neg_div _ _
    rw [he, neg_neg] at hnorm
    have hpos : 0 < d := by linarith
    have hl := (lt_div_iff₀ hpos).2 (show (1 / 400 : ℝ) * d < 1 by linarith)
    rw [hnorm] at hl
    linarith
  have hc (t : unitInterval) : (circle t : OnePoint ℂ) =
      ((⟨poweredReferenceRealChart ((w t)⁻¹ + 19).re, ((w t)⁻¹ + 19).im⟩ : ℂ) :
        OnePoint ℂ) :=
    slitToPowered_coe (L.circle t) (w t) rfl (hn t)
  have him (t : unitInterval) : (w t).im = -(1 / 400 : ℝ) *
      Real.cos ((t : ℝ) * (2 * Real.pi)) := by
    change (AppendixAffineCut.slitPoint i +
      Complex.exp (↑((t : ℝ) * (2 * Real.pi)) * Complex.I) *
        (-(↑(1 / 400 : ℝ) : ℂ) * Complex.I)).im = _
    rw [hslit]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.mul_re,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.I_im, Complex.I_re,
      mul_one, neg_zero, mul_zero, zero_mul, sub_zero, add_zero, zero_add,
      Complex.exp_ofReal_mul_I_re]
    exact mul_comm _ _
  have hheight (t : unitInterval) : poweredHeight (circle t) *
      Complex.normSq (w t) = (1 / 400 : ℝ) * Real.cos ((t : ℝ) * (2 * Real.pi)) := by
    rw [poweredHeight, hc]
    change ((w t)⁻¹ + 19).im * Complex.normSq (w t) = _
    rw [Complex.add_im, Complex.inv_im, show (19 : ℂ).im = 0 by norm_num, add_zero,
      div_mul_cancel₀ _ (Complex.normSq_pos.mpr (hn t)).ne', him, neg_mul, neg_neg]
  let first : unitInterval := ⟨1 / 4, by norm_num⟩
  let last : unitInterval := ⟨3 / 4, by norm_num⟩
  let height (z : ↥(Set.range AppendixAffineCut.slitBranch)ᶜ) : ℝ :=
    OnePoint.rec 0 (fun v : ℂ ↦ -v.im) (z : OnePoint ℂ)
  obtain ⟨hU, hV, hW⟩ := peripheral_circle_slice_regions L.circle height (1 / 400)
    (by norm_num) (fun t ↦ by
      change -(w t).im = _
      rw [him, neg_mul, neg_neg])
  have hs :
      (∀ t, 0 ≤ poweredHeight (peripheralPathSlice circle 0 first t)) ∧
      (∀ t, poweredHeight (peripheralPathSlice circle first last t) ≤ 0) ∧
      (∀ t, 0 ≤ poweredHeight (peripheralPathSlice circle last 1 t)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro t
      let u := peripheralIntervalSegment 0 first t
      change 0 ≤ poweredHeight (circle u)
      have hh := hU t
      change 0 ≤ -(w u).im at hh
      rw [him, neg_mul, neg_neg, ← hheight u] at hh
      exact nonneg_of_mul_nonneg_left hh (Complex.normSq_pos.mpr (hn u))
    · intro t
      let u := peripheralIntervalSegment first last t
      change poweredHeight (circle u) ≤ 0
      have hh := hV t
      change -(w u).im ≤ 0 at hh
      rw [him, neg_mul, neg_neg, ← hheight u] at hh
      exact nonpos_of_mul_nonpos_left hh (Complex.normSq_pos.mpr (hn u))
    · intro t
      let u := peripheralIntervalSegment last 1 t
      change 0 ≤ poweredHeight (circle u)
      have hh := hW t
      change 0 ≤ -(w u).im at hh
      rw [him, neg_mul, neg_neg, ← hheight u] at hh
      exact nonneg_of_mul_nonneg_left hh (Complex.normSq_pos.mpr (hn u))
  let a : ℝ := -1 / d + 1 / 400
  let b : ℝ := -1 / d - 1 / 400
  have h₁ : (↑((1 / 4 : ℝ) * (2 * Real.pi)) : ℂ) * Complex.I =
      (Real.pi : ℂ) / 2 * Complex.I := by
    push_cast
    ring
  have h₃ : (↑((3 / 4 : ℝ) * (2 * Real.pi)) : ℂ) * Complex.I =
      (Real.pi : ℂ) * Complex.I + (Real.pi : ℂ) / 2 * Complex.I := by
    push_cast
    ring
  have hwa : w first = (a : ℂ) := by
    change AppendixAffineCut.slitPoint i +
      Complex.exp (↑((1 / 4 : ℝ) * (2 * Real.pi)) * Complex.I) *
        (-(↑(1 / 400 : ℝ) : ℂ) * Complex.I) = _
    rw [h₁, Complex.exp_pi_div_two_mul_I, hslit, show a = -1 / d + 1 / 400 from rfl, Complex.ofReal_add]
    rw [show Complex.I * (-(↑(1 / 400 : ℝ) : ℂ) * Complex.I) =
        (↑(1 / 400 : ℝ) : ℂ) by
      rw [show Complex.I * (-(↑(1 / 400 : ℝ) : ℂ) * Complex.I) =
        -(↑(1 / 400 : ℝ) : ℂ) * (Complex.I * Complex.I) by ring, Complex.I_mul_I]
      ring]
  have hwb : w last = (b : ℂ) := by
    change AppendixAffineCut.slitPoint i +
      Complex.exp (↑((3 / 4 : ℝ) * (2 * Real.pi)) * Complex.I) *
        (-(↑(1 / 400 : ℝ) : ℂ) * Complex.I) = _
    rw [h₃, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I,
      neg_one_mul, hslit, show b = -1 / d - 1 / 400 from rfl, Complex.ofReal_sub, sub_eq_add_neg]
    rw [show -Complex.I * (-(↑(1 / 400 : ℝ) : ℂ) * Complex.I) =
        -(↑(1 / 400 : ℝ) : ℂ) by
      rw [show -Complex.I * (-(↑(1 / 400 : ℝ) : ℂ) * Complex.I) =
        (↑(1 / 400 : ℝ) : ℂ) * (Complex.I * Complex.I) by ring, Complex.I_mul_I]
      ring]
  let f := poweredReferenceRealChart
  have hmono : StrictMono f :=
    (integerKnotChart poweredReferenceKnot 19 poweredReferenceKnot_step).property.1
  let x := f (19 + a⁻¹)
  let y := f (19 + b⁻¹)
  have hx : (circle first : OnePoint ℂ) = ((x : ℂ) : OnePoint ℂ) := by
    rw [hc, hwa, ← Complex.ofReal_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_add]
    apply congrArg OnePoint.some
    apply Complex.ext <;> simp [x, f, add_comm]
  have hy : (circle last : OnePoint ℂ) = ((y : ℂ) : OnePoint ℂ) := by
    rw [hc, hwb, ← Complex.ofReal_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_add]
    apply congrArg OnePoint.some
    apply Complex.ext <;> simp [y, f, add_comm]
  obtain ⟨hxa, hxb, hya, hyb⟩ := appendix_crossing_bounds d hd hD
  rw [hlabel] at hxa hxb hya hyb
  have hk (l : Fin 20) : f l.val = (MarkedFullBaseChart.position referenceParameter l).re :=
    poweredReferenceRealChart_at_knot l
  have hx₁ (l : Fin 20) (hl : l < j.castSucc) :
      (MarkedFullBaseChart.position referenceParameter l).re < x := by
    rw [← hk]
    apply hmono
    have h : l.val + 1 ≤ j.val := by exact hl
    have h' : (l.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
    change (l.val : ℝ) < 19 + (-1 / d + 1 / 400)⁻¹
    linarith
  have hx₂ (l : Fin 20) (hl : j.castSucc ≤ l) :
      x < (MarkedFullBaseChart.position referenceParameter l).re := by
    rw [← hk]
    apply hmono
    exact hxb.trans_le (by exact_mod_cast (show j.val ≤ l.val from hl))
  have hy₁ (l : Fin 20) (hl : l < j.succ) :
      (MarkedFullBaseChart.position referenceParameter l).re < y := by
    rw [← hk]
    apply hmono
    exact (show (l.val : ℝ) ≤ j.val by
      exact_mod_cast (Nat.le_of_lt_succ (show l.val < j.val + 1 from hl))).trans_lt hya
  have hy₂ (l : Fin 20) (hl : j.succ ≤ l) :
      y < (MarkedFullBaseChart.position referenceParameter l).re := by
    rw [← hk]
    apply hmono
    exact hyb.trans_le (by exact_mod_cast (show j.val + 1 ≤ l.val from hl))
  obtain ⟨xl, hxl, hxl₁, hxl₂⟩ := (hcuts j.castSucc).1
  obtain ⟨yr, hyr, hyr₁, hyr₂⟩ := (hcuts j.succ).1
  let left := poweredRealConnector xl x hxl hx
    (real_connector_avoids j.castSucc _ _ hxl₁ hxl₂ hx₁ hx₂)
  let right := poweredRealConnector yr y hyr hy
    (real_connector_avoids j.succ _ _ hyr₁ hyr₂ hy₁ hy₂)
  exact powered_circle_slice_cut_bigon q circle hq hs j.castSucc j.succ
    (cuts j.castSucc) (cuts j.succ) (hcuts j.castSucc) (hcuts j.succ)
    left right (fun t ↦ Complex.ofReal_im _) (fun t ↦ Complex.ofReal_im _)

/-- Adjacent gap cuts recover the finite Appendix lassos in powered label order.
Source: `peripheral_standard_finite_lasso`, transported through the powered real chart. -/
theorem powered_appendix_adjacent_gap_cuts_aux :
    ∃ cuts : Fin 20 → Path o o,
      (∀ i, poweredGapCut i (cuts i)) ∧
      ∀ j : Fin 19, poweredAppendixClasses j.castSucc =
        FundamentalGroup.fromPath ⟦(cuts j.castSucc).trans (cuts j.succ).symm⟧ := by
  classical
  choose cuts hcuts using powered_gap_cut_at_label
  exact ⟨cuts, hcuts, fun j ↦ congrArg FundamentalGroup.fromPath
    (Quotient.sound (powered_finite_lasso_cut_bigon cuts hcuts j))⟩

#print axioms powered_appendix_adjacent_gap_cuts_aux

set_option maxHeartbeats 400000 in
/-- The left and right real gaps give the two crossings of the positive collar.
Source: `peripheral_standard_gap_boundary_comparison` and `peripheral_boundary_bigon`. -/
theorem powered_interval_collar_gap_cuts_aux
    (k : Fin 17) {a : X} (approach : Path o a) (circle : Path a a)
    (hboundary : innerBoundary k approach circle) (cuts : Fin 20 → Path o o)
    (hcuts : ∀ i, poweredGapCut i (cuts i)) :
    (approach.trans (circle.trans approach.symm)).Homotopic
      ((cuts (Fin.ofNat 20 (plumbingLeft k - 1))).trans
        (cuts (Fin.ofNat 20 (plumbingRight k))).symm) := by
  let c := centre k
  let r := (collarRadii k).1
  let l := Fin.ofNat 20 (plumbingLeft k - 1)
  let u := Fin.ofNat 20 (plumbingRight k)
  have hr : 0 ≤ r := by
    obtain ⟨j, hj⟩ := moving_nonempty k
    exact (norm_nonneg _).trans ((collar_mark_gap k j).1 hj).le
  have hq (t : unitInterval) : 0 ≤ poweredHeight (approach t) := by
    rcases hboundary.1 t with h | ⟨y, hy, h⟩
    · rw [poweredHeight, h]
      exact le_rfl
    · rw [poweredHeight, h]
      change 0 ≤ (c + (y : ℂ) * Complex.I).im
      simpa only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, c, centre_im, zero_add] using
        hr.trans hy
  have hc (t : unitInterval) :
      poweredHeight (circle t) = r * Real.cos ((t : ℝ) * (2 * Real.pi)) := by
    rw [poweredHeight, hboundary.2 t]
    change (c + Complex.exp (↑((t : ℝ) * (2 * Real.pi)) * Complex.I) *
      ((r : ℂ) * Complex.I)).im = _
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_im, Complex.I_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, mul_one, add_zero, sub_zero,
      c, centre_im, zero_add]
    rw [Complex.exp_ofReal_mul_I_re]
    exact mul_comm _ _
  have hfirst : (circle ⟨1 / 4, by norm_num⟩ : OnePoint ℂ) =
      (((c.re - r : ℝ) : ℂ) : OnePoint ℂ) := by
    rw [hboundary.2]
    change (↑(c + Complex.exp (↑((1 / 4 : ℝ) * (2 * Real.pi)) * Complex.I) *
      ((r : ℂ) * Complex.I)) : OnePoint ℂ) = _
    have ht : (1 / 4 : ℝ) * (2 * Real.pi) = Real.pi / 2 := by ring
    have hi : Complex.I * ((r : ℂ) * Complex.I) = -(r : ℂ) := by
      rw [show Complex.I * ((r : ℂ) * Complex.I) = (r : ℂ) * (Complex.I * Complex.I) by ring,
        Complex.I_mul_I, mul_neg_one]
    rw [ht, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I, hi]
    apply congrArg OnePoint.some
    apply Complex.ext <;>
      simp [c, centre_im, sub_eq_add_neg]
  have hlast : (circle ⟨3 / 4, by norm_num⟩ : OnePoint ℂ) =
      (((c.re + r : ℝ) : ℂ) : OnePoint ℂ) := by
    rw [hboundary.2]
    change (↑(c + Complex.exp (↑((3 / 4 : ℝ) * (2 * Real.pi)) * Complex.I) *
      ((r : ℂ) * Complex.I)) : OnePoint ℂ) = _
    have ht : (↑((3 / 4 : ℝ) * (2 * Real.pi)) : ℂ) * Complex.I =
        (Real.pi : ℂ) * Complex.I + ((Real.pi : ℂ) / 2) * Complex.I := by
      push_cast
      ring
    have hi : (-Complex.I) * ((r : ℂ) * Complex.I) = (r : ℂ) := by
      rw [show (-Complex.I) * ((r : ℂ) * Complex.I) = -(r : ℂ) * (Complex.I * Complex.I) by ring,
        Complex.I_mul_I, mul_neg_one, neg_neg]
    rw [ht, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I,
      neg_one_mul, hi]
    apply congrArg OnePoint.some
    apply Complex.ext <;> simp [Complex.ofReal_add, c, centre_im]
  obtain ⟨x, hx, hx₁, hx₂⟩ := (hcuts l).1
  obtain ⟨y, hy, hy₁, hy₂⟩ := (hcuts u).1
  obtain ⟨hl₁, hl₂, hu₁, hu₂⟩ := collar_left_right_gaps k
  let left := poweredRealConnector x (c.re - r) hx hfirst
    (real_connector_avoids l _ _ hx₁ hx₂ hl₁ hl₂)
  let right := poweredRealConnector y (c.re + r) hy hlast
    (real_connector_avoids u _ _ hy₁ hy₂ hu₁ hu₂)
  exact powered_circle_cut_bigon approach circle hq r hr hc l u (cuts l) (cuts u)
    (hcuts l) (hcuts u) left right (fun t ↦ Complex.ofReal_im _)
    (fun t ↦ Complex.ofReal_im _)

#print axioms powered_interval_collar_gap_cuts_aux

theorem powered_interval_boundary_product_aux
    (k : Fin 17) {a : X} (approach : Path o a) (circle : Path a a)
    (hboundary : innerBoundary k approach circle) :
    FundamentalGroup.fromPath ⟦approach.trans (circle.trans approach.symm)⟧ =
      peripheralIntervalProduct poweredAppendixClasses
        (Fin.ofNat 20 (plumbingLeft k - 1)) (Fin.ofNat 20 (plumbingRight k - 1)) := by
  obtain ⟨cuts, hcuts, hclasses⟩ := powered_appendix_adjacent_gap_cuts_aux
  let l : Fin 19 := Fin.ofNat 19 (plumbingLeft k - 1)
  let r : Fin 19 := Fin.ofNat 19 (plumbingRight k - 1)
  have hb : ∀ k : Fin 17,
      (Fin.ofNat 19 (plumbingLeft k - 1)).castSucc = Fin.ofNat 20 (plumbingLeft k - 1) ∧
      (Fin.ofNat 19 (plumbingRight k - 1)).castSucc = Fin.ofNat 20 (plumbingRight k - 1) ∧
      (Fin.ofNat 19 (plumbingRight k - 1)).succ = Fin.ofNat 20 (plumbingRight k) ∧
      Fin.ofNat 19 (plumbingLeft k - 1) ≤ Fin.ofNat 19 (plumbingRight k - 1) := by
    decide +kernel
  obtain ⟨hl, hr, hs, hle⟩ := hb k
  change l.castSucc = _ at hl
  change r.castSucc = _ at hr
  change r.succ = _ at hs
  change l ≤ r at hle
  rw [Quotient.sound (powered_interval_collar_gap_cuts_aux k approach circle hboundary cuts hcuts),
    ← hl, ← hr, ← hs]
  let f (j : Fin 20) : Fibre := FundamentalGroup.fromPath ⟦(cuts j).trans (cuts 0).symm⟧
  have hdiff (j : Fin 19) :
      poweredAppendixClasses j.castSucc = (f j.succ)⁻¹ * f j.castSucc :=
    (hclasses j).trans (peripheral_arc_difference _ _ _)
  rw [peripheral_interval_chain_difference poweredAppendixClasses f hdiff l r hle]
  exact peripheral_arc_difference _ _ _

#print axioms powered_interval_boundary_product_aux

-- Compactify a vertical cut at both ends by inverting a bounded complex path.
set_option maxHeartbeats 400000 in
private theorem powered_vertical_gap_cut (i : Fin 20) (x : ℝ)
    (hl : ∀ j : Fin 20, j < i → (MarkedFullBaseChart.position referenceParameter j).re < x)
    (hr : ∀ j : Fin 20, i ≤ j → x < (MarkedFullBaseChart.position referenceParameter j).re) :
    ∃ p : Path o o, poweredGapCut i p ∧
      ∀ t, (p t : OnePoint ℂ) = OnePoint.infty ∨
        ∃ w : ℂ, (p t : OnePoint ℂ) = (w : OnePoint ℂ) ∧ w.re = x := by
  let a (t : unitInterval) : ℝ := t.val * (1 - t.val)
  let b (t : unitInterval) : ℝ := 1 - 2 * t.val
  let d (t : unitInterval) : ℂ := (a t : ℂ) + (b t : ℂ) * Complex.I
  have ha (t : unitInterval) : 0 ≤ a t :=
    mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)
  have hd (t : unitInterval) : d t ≠ 0 := by
    intro h
    have hb := congrArg Complex.im h
    simp only [d, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add, Complex.zero_im] at hb
    have ht : t.val = 1 / 2 := by
      dsimp only [b] at hb
      linarith
    have hat : a t = 1 / 4 := by norm_num [a, ht]
    have hc := congrArg Complex.re h
    simp only [d, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.zero_re] at hc
    linarith
  let q (t : unitInterval) : ℂ := (a t : ℂ) / d t
  let c : ℂ := ((x - 1 : ℝ) : ℂ)
  let f (t : unitInterval) := cutInversion c (q t : OnePoint ℂ)
  have hz (t : unitInterval) (ht : a t = 0) : f t = OnePoint.infty := by
    simp only [f, q, ht, Complex.ofReal_zero, zero_div, cutInversion_zero]
  have hf (t : unitInterval) (ht : a t ≠ 0) :
      f t = ((x : ℂ) + ((b t / a t : ℝ) : ℂ) * Complex.I : ℂ) := by
    have ht' : (a t : ℂ) ≠ 0 := by exact_mod_cast ht
    have hs : (x : ℂ) + ((b t / a t : ℝ) : ℂ) * Complex.I - c = d t / (a t : ℂ) := by
      simp only [d, c, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div]
      field_simp [ht'] <;> ring
    have hq : q t = ((x : ℂ) + ((b t / a t : ℝ) : ℂ) * Complex.I - c)⁻¹ := by
      rw [hs, inv_div]
    change cutInversion c (q t : OnePoint ℂ) = _
    rw [hq, cutInversion_displacement]
    exact sub_ne_zero.mp (hs ▸ div_ne_zero (hd t) ht')
  have hre (t : unitInterval) : ((x : ℂ) + ((b t / a t : ℝ) : ℂ) * Complex.I).re = x := by
    simp [Complex.mul_re]
  have him (t : unitInterval) : ((x : ℂ) + ((b t / a t : ℝ) : ℂ) * Complex.I).im =
      b t / a t := by simp [Complex.mul_im]
  have hav (t : unitInterval) : f t ∉ Set.range (centreCover referenceParameter).branch := by
    by_cases ht : a t = 0
    · rw [hz t ht]
      exact (centreInfinity referenceParameter).property
    rintro ⟨j, hj⟩
    rw [congrFun (MarkedFullBaseGlobalSheet.centre_branch referenceParameter) j, hf t ht] at hj
    have he := (congrArg Complex.re (OnePoint.coe_injective hj)).trans (hre t)
    by_cases hij : j < i
    · exact (hl j hij).ne he
    · exact (hr j (le_of_not_gt hij)).ne he.symm
  have hq : Continuous q := by
    apply Continuous.div
    · dsimp only [a]
      fun_prop
    · dsimp only [d, a, b]
      fun_prop
    · exact hd
  let p : Path o o :=
    { toFun := fun t ↦ ⟨f t, hav t⟩
      continuous_toFun := ((cutInversion c).continuous.comp
        (OnePoint.continuous_coe.comp hq)).subtype_mk _
      source' := Subtype.ext (hz 0 (by simp [a]))
      target' := Subtype.ext (hz 1 (by simp [a])) }
  refine ⟨p, ⟨?_, ?_, ?_⟩, ?_⟩
  · let t : unitInterval := ⟨1 / 2, by norm_num⟩
    refine ⟨x, ?_, hl, hr⟩
    change f t = _
    rw [hf t (by norm_num [a, t])]
    norm_num [b, t]
  · intro t ht
    by_cases he : a t = 0
    · exact Or.inl (hz t he)
    refine Or.inr ⟨_, hf t he, ?_⟩
    rw [him]
    exact div_nonneg (by dsimp only [b]; linarith) (ha t)
  · intro t ht
    by_cases he : a t = 0
    · exact Or.inl (hz t he)
    refine Or.inr ⟨_, hf t he, ?_⟩
    rw [him]
    exact div_nonpos_of_nonpos_of_nonneg (by dsimp only [b]; linarith) (ha t)
  · intro t
    by_cases he : a t = 0
    · exact Or.inl (hz t he)
    exact Or.inr ⟨_, hf t he, hre t⟩

private theorem collar_map_fixed_exterior (k : Fin 17) (hfix : poweredIntervalCollarFixes k)
    (z : X) (h : (z : OnePoint ℂ) = OnePoint.infty ∨
      ∃ w : ℂ, (z : OnePoint ℂ) = (w : OnePoint ℂ) ∧ (collarRadii k).2 ≤ ‖w - centre k‖) :
    collarMap k hfix z = z := by
  apply Subtype.ext
  change supportedMotion (centre k) (collarRadii k) (markedRootPlumbingExponent k) 1
    (z : OnePoint ℂ) = (z : OnePoint ℂ)
  rcases h with h | ⟨w, hw, hn⟩
  · rw [h]
    rfl
  · rw [hw]
    change (↑(Complex.exp (↑(((1 : ℝ) * markedRootPlumbingExponent k) *
      peripheralAnnulusAngle (collarRadii k).1 (collarRadii k).2 ‖w + -centre k‖) *
      Complex.I) * (w + -centre k) + -(-centre k)) : OnePoint ℂ) = (w : OnePoint ℂ)
    rw [← sub_eq_add_neg w (centre k), peripheral_annulus_angle_outer (collar_span k) hn]
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, neg_neg,
      ← sub_eq_add_neg, sub_add_cancel]

private theorem collar_map_fixed_class (k : Fin 17) (hfix : poweredIntervalCollarFixes k)
    (p : Path o o) (hp : ∀ t, collarMap k hfix (p t) = p t) :
    poweredIntervalCollarEndpoint k hfix (FundamentalGroup.fromPath ⟦p⟧) =
      FundamentalGroup.fromPath ⟦p⟧ := by
  change FundamentalGroup.mapOfEq (collarMap k hfix) (collarMap_base k hfix)
    (FundamentalGroup.fromPath ⟦p⟧) = _
  rw [FundamentalGroup.mapOfEq_apply]
  change FundamentalGroup.fromPath ⟦(p.map (collarMap k hfix).continuous).cast
    (collarMap_base k hfix).symm (collarMap_base k hfix).symm⟧ = _
  rw [peripheral_path_map_fixed _ (collarMap_base k hfix) (collarMap_base k hfix) p hp]

private theorem exterior_mark_re (k : Fin 17) :
    let x := fun j : Fin 20 ↦ (MarkedFullBaseChart.position referenceParameter j).re
    let c := (centre k).re
    let R := (collarRadii k).2
    (∀ j, j < Fin.ofNat 20 (plumbingLeft k - 1) → x j < c - R) ∧
      (∀ j, Fin.ofNat 20 (plumbingRight k) ≤ j → c + R < x j) := by
  have hm : ∀ k : Fin 17, ∀ j : Fin 20, k ∈ plumbingChain j ↔
      Fin.ofNat 20 (plumbingLeft k - 1) ≤ j ∧ j < Fin.ofNat 20 (plumbingRight k) := by
    decide +kernel
  obtain ⟨hl, _, _, hr⟩ := collar_left_right_gaps k
  have hdist (j : Fin 20) (hj : k ∉ plumbingChain j) :
      (collarRadii k).2 < |(MarkedFullBaseChart.position referenceParameter j).re - (centre k).re| := by
    have h := (collar_mark_gap k j).2 (fun h ↦ hj (Finset.mem_filter.mp h).2)
    have hi : (MarkedFullBaseChart.position referenceParameter j - centre k).im = 0 := by
      rw [Complex.sub_im, referencePosition_eq_real, Complex.ofReal_im, centre_im, sub_zero]
    have he : (↑((MarkedFullBaseChart.position referenceParameter j).re - (centre k).re) : ℂ) =
        MarkedFullBaseChart.position referenceParameter j - centre k :=
      Complex.ext (by rw [Complex.ofReal_re, Complex.sub_re]) (by rw [Complex.ofReal_im, hi])
    rwa [← he, Complex.norm_real, Real.norm_eq_abs] at h
  obtain ⟨j₀, hj₀⟩ := moving_nonempty k
  have hj₀norm : ‖MarkedFullBaseChart.position referenceParameter j₀ - centre k‖ ≤ (radii k).1 :=
    Finset.le_sup' (fun j ↦ ‖MarkedFullBaseChart.position referenceParameter j - centre k‖) hj₀
  have hpos : 0 ≤ (collarRadii k).1 := (norm_nonneg _).trans (hj₀norm.trans (by
    have h := (varyingRadii_bounds k 1).1
    simpa [varyingRadii] using h))
  dsimp only
  constructor
  · intro j hj
    have hs := hl j hj
    have h := hdist j (fun h ↦ (not_le_of_gt hj) ((hm k j).mp h).1)
    rw [abs_of_neg (by linarith)] at h
    linarith
  · intro j hj
    have hs := hr j hj
    have h := hdist j (fun h ↦ (not_lt_of_ge hj) ((hm k j).mp h).2)
    rw [abs_of_pos (by linarith)] at h
    linarith

set_option maxHeartbeats 400000 in
private theorem collar_exterior_fixed_cut (k : Fin 17) (hfix : poweredIntervalCollarFixes k)
    (i : Fin 20)
    (hi : i ≤ Fin.ofNat 20 (plumbingLeft k - 1) ∨ Fin.ofNat 20 (plumbingRight k) ≤ i) :
    ∃ p : Path o o, poweredGapCut i p ∧ ∀ t, collarMap k hfix (p t) = p t := by
  obtain ⟨q, hq⟩ := powered_gap_cut_at_label i
  obtain ⟨u, _, hul, hur⟩ := hq.1
  let c := (centre k).re
  let R := (collarRadii k).2
  let x := fun j : Fin 20 ↦ (MarkedFullBaseChart.position referenceParameter j).re
  obtain ⟨hl, hr⟩ := exterior_mark_re k
  have aux (v : ℝ) (hv : R ≤ |v - c|)
      (hvl : ∀ j, j < i → x j < v) (hvr : ∀ j, i ≤ j → v < x j) :
      ∃ p : Path o o, poweredGapCut i p ∧ ∀ t, collarMap k hfix (p t) = p t := by
    obtain ⟨p, hp, hpt⟩ := powered_vertical_gap_cut i v hvl hvr
    refine ⟨p, hp, fun t ↦ collar_map_fixed_exterior k hfix (p t) ?_⟩
    rcases hpt t with hh | ⟨w, hw, hre⟩
    · exact Or.inl hh
    · refine Or.inr ⟨w, hw, hv.trans ?_⟩
      rw [← hre, ← Complex.sub_re]
      exact Complex.abs_re_le_norm _
  rcases hi with hi | hi
  · let v := min u (c - R)
    have hv : v ≤ c - R := min_le_right _ _
    have hdist : R ≤ |v - c| := by
      rw [abs_sub_comm]
      exact (show R ≤ c - v by linarith).trans (le_abs_self _)
    apply aux v hdist
    · intro j hj
      exact lt_min (hul j hj) (hl j (hj.trans_le hi))
    · intro j hj
      exact (min_le_left _ _).trans_lt (hur j hj)
  · let v := max u (c + R)
    have hv : c + R ≤ v := le_max_right _ _
    have hdist : R ≤ |v - c| := (show R ≤ v - c by linarith).trans (le_abs_self _)
    apply aux v hdist
    · intro j hj
      exact (hul j hj).trans_le (le_max_left _ _)
    · intro j hj
      exact max_lt (hur j hj) (hr j (hi.trans hj))

set_option maxHeartbeats 400000 in
private theorem collar_outer_lasso_fixed (k : Fin 17) (hfix : poweredIntervalCollarFixes k) :
    poweredIntervalCollarEndpoint k hfix (poweredAppendixClasses 19) = poweredAppendixClasses 19 := by
  let p := (appendixOuterLoop.map slitToPowered.continuous).cast
    slitToPowered_base.symm slitToPowered_base.symm
  have hp : poweredReferenceAppendixPath 19 = p := by
    unfold poweredReferenceAppendixPath appendixSourceLoop appendixSlitLoop
    change _ = p
    apply Path.ext
    funext t
    rfl
  change poweredIntervalCollarEndpoint k hfix
    (FundamentalGroup.fromPath ⟦poweredReferenceAppendixPath 19⟧) = _
  change _ = FundamentalGroup.fromPath ⟦poweredReferenceAppendixPath 19⟧
  rw [hp]
  apply collar_map_fixed_class
  intro t
  apply collar_map_fixed_exterior
  let z := appendixOuterLoop t
  change (slitToPowered z : OnePoint ℂ) = OnePoint.infty ∨ _
  have hlabel : ∀ k : Fin 17, Fin.ofNat 20 (plumbingRight k) ≤ (18 : Fin 20) := by
    decide +kernel
  have hright := (exterior_mark_re k).2 18 (hlabel k)
  have hcoord (w : ℂ) (hw : (z : OnePoint ℂ) = (w : OnePoint ℂ)) (hne : w ≠ 0)
      (hre : 18 ≤ (w⁻¹ + 19).re) :
      ∃ v : ℂ, (slitToPowered z : OnePoint ℂ) = (v : OnePoint ℂ) ∧
        (collarRadii k).2 ≤ ‖v - centre k‖ := by
    let v : ℂ := ⟨poweredReferenceRealChart (w⁻¹ + 19).re, (w⁻¹ + 19).im⟩
    refine ⟨v, slitToPowered_coe z w hw hne, ?_⟩
    have hmono : StrictMono poweredReferenceRealChart :=
      (integerKnotChart poweredReferenceKnot 19 poweredReferenceKnot_step).property.1
    have h := hmono.monotone hre
    change poweredReferenceRealChart (18 : Fin 20).val ≤ v.re at h
    rw [poweredReferenceRealChart_at_knot] at h
    have hv := Complex.abs_re_le_norm (v - centre k)
    rw [Complex.sub_re] at hv
    linarith [le_abs_self (v.re - (centre k).re)]
  have hz : z ∈ Set.range appendixOuterStem ∪ (Set.range appendixOuterCircle ∪
      Set.range appendixOuterStem.symm) := by
    rw [← Path.trans_range, ← Path.trans_range]
    exact ⟨t, rfl⟩
  have hstem (u : unitInterval) (hu : appendixOuterStem u = z) :
      (slitToPowered z : OnePoint ℂ) = OnePoint.infty ∨
        ∃ v : ℂ, (slitToPowered z : OnePoint ℂ) = (v : OnePoint ℂ) ∧
          (collarRadii k).2 ≤ ‖v - centre k‖ := by
    rcases eq_or_lt_of_le u.property.1 with he | he
    · have hu0 : u = 0 := Subtype.ext he.symm
      left
      rw [← hu, hu0, appendixOuterStem.source, slitToPowered_base]
      rfl
    · let w : ℝ := 3 * u.val
      have hw : 0 < w := mul_pos (by norm_num) he
      right
      apply hcoord (w : ℂ) (by rw [← hu]; rfl) (by exact_mod_cast hw.ne')
      rw [← Complex.ofReal_inv, Complex.add_re, Complex.ofReal_re]
      have h19 : (19 : ℂ).re = 19 := by norm_num
      linarith [inv_nonneg.mpr hw.le]
  rcases hz with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩
  · exact hstem u hu
  · let w := appendixOuterCirclePoint u
    have hn : ‖w‖ = 3 := by
      dsimp only [w, appendixOuterCirclePoint]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      norm_num
    have hne : w ≠ 0 := by intro he; simp [he] at hn
    right
    apply hcoord w (by rw [← hu]; rfl) hne
    have hb := Complex.abs_re_le_norm w⁻¹
    rw [norm_inv, hn] at hb
    rw [Complex.add_re]
    have h19 : (19 : ℂ).re = 19 := by norm_num
    linarith [neg_abs_le (w⁻¹).re]
  · exact hstem (unitInterval.symm u) hu

end MarkedFullBaseMeridianIntervalWordProofs

theorem powered_interval_interior_word_aux
    (k : Fin 17) (hfix : poweredIntervalCollarFixes k) (j : Fin 20)
    (hj : Fin.ofNat 20 (plumbingLeft k - 1) ≤ j ∧ j ≤ Fin.ofNat 20 (plumbingRight k - 1)) :
    let γ := poweredAppendixClasses
    let w := poweredSlitConjugator γ k j
    poweredIntervalCollarEndpoint k hfix (γ j) = w * γ j * w⁻¹ := by
  obtain ⟨z, stem, circle, hupper, hinner, hcircle, hrep⟩ :=
    MarkedFullBaseMeridianIntervalWordProofs.powered_interval_interior_representative_aux k hfix j hj
  have hz : MarkedFullBaseMeridianIntervalWordProofs.collarMap k hfix z = z := by
    simpa only [circle.source] using hcircle 0
  obtain ⟨a, approach, boundary, hboundary, hstem⟩ :=
    MarkedFullBaseMeridianIntervalWordProofs.powered_interval_interior_stem_aux k hfix stem hupper hinner hz
  rw [MarkedFullBaseMeridianIntervalWordProofs.powered_interval_boundary_product_aux k approach boundary hboundary] at hstem
  dsimp only
  rw [poweredSlitConjugator, ite_eq_left hj, inv_inv]
  let base := centreInfinity referenceParameter
  let E := MarkedFullBaseMeridianIntervalWordProofs.collarMap k hfix
  have hbase : E base = base := MarkedFullBaseMeridianIntervalWordProofs.collarMap_base k hfix
  let mapped : Path base z := (stem.map E.continuous).cast hbase.symm hz.symm
  have hmap : circle.map E.continuous = circle.cast hz hz := by
    apply Path.ext
    funext t
    exact hcircle t
  have hloop :
      ((stem.trans (circle.trans stem.symm)).map E.continuous).cast
        hbase.symm hbase.symm =
      mapped.trans (circle.trans mapped.symm) := by
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm, hmap]
    rfl
  rw [← hrep]
  change FundamentalGroup.mapOfEq E hbase
    (FundamentalGroup.fromPath ⟦stem.trans (circle.trans stem.symm)⟧) = _
  rw [FundamentalGroup.mapOfEq_apply]
  change FundamentalGroup.fromPath
    ⟦((stem.trans (circle.trans stem.symm)).map E.continuous).cast
        hbase.symm hbase.symm⟧ = _
  rw [hloop, peripheral_stem_difference_action]
  exact congrArg (fun d : Fibre ↦ d⁻¹ *
    FundamentalGroup.fromPath ⟦stem.trans (circle.trans stem.symm)⟧ * d) hstem

#print axioms powered_interval_interior_word_aux

theorem powered_interval_exterior_lasso_aux
    (k : Fin 17) (hfix : poweredIntervalCollarFixes k) (j : Fin 20)
    (hj : ¬ (Fin.ofNat 20 (plumbingLeft k - 1) ≤ j ∧ j ≤ Fin.ofNat 20 (plumbingRight k - 1))) :
    poweredIntervalCollarEndpoint k hfix (poweredAppendixClasses j) = poweredAppendixClasses j := by
  classical
  by_cases hlast : j = 19
  · subst j
    exact MarkedFullBaseMeridianIntervalWordProofs.collar_outer_lasso_fixed k hfix
  have hjlast : j ≠ Fin.last 19 := hlast
  obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hjlast
  let l : Fin 20 := Fin.ofNat 20 (plumbingLeft k - 1)
  let u : Fin 20 := Fin.ofNat 20 (plumbingRight k)
  have hupper : ∀ (k : Fin 17) (i : Fin 19),
      ¬ (i.castSucc ≤ Fin.ofNat 20 (plumbingRight k - 1)) →
        Fin.ofNat 20 (plumbingRight k) ≤ i.castSucc := by
    decide +kernel
  have hcases : i.succ ≤ l ∨ u ≤ i.castSucc := by
    by_cases hleft : i.castSucc < l
    · exact Or.inl hleft
    · exact Or.inr (hupper k i (fun hright ↦ hj ⟨le_of_not_gt hleft, hright⟩))
  have hsucc : i.castSucc < i.succ := Fin.castSucc_lt_succ
  have hfirst : i.castSucc ≤ l ∨ u ≤ i.castSucc :=
    hcases.elim (fun h ↦ Or.inl (hsucc.le.trans h)) Or.inr
  have hsecond : i.succ ≤ l ∨ u ≤ i.succ :=
    hcases.elim Or.inl (fun h ↦ Or.inr (h.trans hsucc.le))
  obtain ⟨p, hp, hpfix⟩ :=
    MarkedFullBaseMeridianIntervalWordProofs.collar_exterior_fixed_cut k hfix i.castSucc hfirst
  obtain ⟨q, hq, hqfix⟩ :=
    MarkedFullBaseMeridianIntervalWordProofs.collar_exterior_fixed_cut k hfix i.succ hsecond
  choose other hother using MarkedFullBaseMeridianIntervalWordProofs.powered_gap_cut_at_label
  let cuts (j : Fin 20) := if j = i.castSucc then p else if j = i.succ then q else other j
  have hne : i.succ ≠ i.castSucc := hsucc.ne.symm
  have hcutp : cuts i.castSucc = p := by
    dsimp only [cuts]
    rw [ite_eq_left rfl]
  have hcutq : cuts i.succ = q := by
    dsimp only [cuts]
    rw [ite_eq_right hne, ite_eq_left rfl]
  have hc (j : Fin 20) : MarkedFullBaseMeridianIntervalWordProofs.poweredGapCut j (cuts j) := by
    by_cases hjp : j = i.castSucc
    · subst j
      rw [hcutp]
      exact hp
    by_cases hjq : j = i.succ
    · subst j
      rw [hcutq]
      exact hq
    · dsimp only [cuts]
      rw [ite_eq_right hjp, ite_eq_right hjq]
      exact hother j
  have hrep := congrArg FundamentalGroup.fromPath
    (Quotient.sound (MarkedFullBaseMeridianIntervalWordProofs.powered_finite_lasso_cut_bigon cuts hc i))
  change poweredAppendixClasses i.castSucc = _ at hrep
  rw [hcutp, hcutq] at hrep
  rw [hrep]
  apply MarkedFullBaseMeridianIntervalWordProofs.collar_map_fixed_class
  intro t
  have ht : (p.trans q.symm) t ∈ Set.range p ∪ Set.range q.symm := by
    rw [← Path.trans_range]
    exact ⟨t, rfl⟩
  rcases ht with ⟨v, hv⟩ | ⟨v, hv⟩
  · exact hv ▸ hpfix v
  · exact hv ▸ hqfix (unitInterval.symm v)

#print axioms powered_interval_exterior_lasso_aux


theorem powered_meridian_endpoint_interval_word_aux
    (k : Fin 17) (j : Fin 20) :
    let w := poweredSlitConjugator poweredAppendixClasses k j
    referenceMeridianEndpoint k (poweredAppendixClasses j) =
      w * poweredAppendixClasses j * w⁻¹ := by
  obtain ⟨hfix, hendpoint⟩ := powered_interval_narrowed_endpoint_aux k
  rw [← hendpoint]
  by_cases hj : Fin.ofNat 20 (plumbingLeft k - 1) ≤ j ∧
      j ≤ Fin.ofNat 20 (plumbingRight k - 1)
  · exact powered_interval_interior_word_aux k hfix j hj
  · dsimp only
    rw [powered_interval_exterior_lasso_aux k hfix j hj]
    simp only [poweredSlitConjugator, if_neg hj, one_mul, inv_one, mul_one]

#print axioms powered_meridian_endpoint_interval_word_aux

set_option maxHeartbeats 400000 in
theorem powered_meridian_interval_word_sign_check_aux
    :
    let γ := poweredAppendixClasses
    let p := poweredSlitConjugator γ 0 0
    referenceMeridianEndpoint 0 (γ 0) = p * γ 0 * p⁻¹ ∧
      referenceMeridianEndpoint 0 (γ 0) ≠ p⁻¹ * γ 0 * p ∧
      ¬ ∃ c : Fibre, ∀ j : Fin 20,
        let w := c * (poweredSlitConjugator γ 0 j)⁻¹
        referenceMeridianEndpoint 0 (γ j) = w * γ j * w⁻¹ := by
  dsimp only
  have hendpoint := powered_meridian_endpoint_interval_word_aux 0 0
  dsimp only at hendpoint
  obtain ⟨ρ, hγ, hp⟩ := MarkedFullBaseMeridianDetector.label_zero_detector
  have hwords :
      ρ (referenceMeridianEndpoint 0 (poweredAppendixClasses 0)) 1 = 2 ∧
        ρ ((poweredSlitConjugator poweredAppendixClasses 0 0)⁻¹ * poweredAppendixClasses 0 *
          poweredSlitConjugator poweredAppendixClasses 0 0) 1 = 1 := by
    rw [hendpoint]
    simp only [map_mul, map_inv, hγ 0 (by decide), hp]
    decide +kernel
  have hne : referenceMeridianEndpoint 0 (poweredAppendixClasses 0) ≠
      (poweredSlitConjugator poweredAppendixClasses 0 0)⁻¹ * poweredAppendixClasses 0 *
        poweredSlitConjugator poweredAppendixClasses 0 0 := by
    intro he
    have h := congrArg (fun x : Fibre ↦ ρ x 1) he
    exact (by decide : (2 : Fin 5) ≠ 1) (hwords.1.symm.trans (h.trans hwords.2))
  refine ⟨hendpoint, hne, ?_⟩
  rintro ⟨c, hc⟩
  let C := ρ c
  have hfixed (j : Fin 20) (hj : j ≠ 19)
      (hout : ¬ (Fin.ofNat 20 (plumbingLeft 0 - 1) ≤ j ∧
        j ≤ Fin.ofNat 20 (plumbingRight 0 - 1))) (q : Fin 5) :
      C (MarkedFullBaseMeridianDetector.finiteDetectorValue j q) =
        MarkedFullBaseMeridianDetector.finiteDetectorValue j (C q) := by
    have h := hc j
    have hw : poweredSlitConjugator poweredAppendixClasses 0 j = 1 := if_neg hout
    have he := powered_meridian_endpoint_interval_word_aux 0 j
    dsimp only at he
    simp only [hw, inv_one, one_mul, mul_one] at he h
    rw [he] at h
    have hcomm : c * poweredAppendixClasses j = poweredAppendixClasses j * c := by
      calc
        c * poweredAppendixClasses j =
            (c * poweredAppendixClasses j * c⁻¹) * c := by
              rw [mul_assoc, inv_mul_cancel, mul_one]
        _ = poweredAppendixClasses j * c := congrArg (· * c) h.symm
    have hmap := congrArg (fun x : Fibre ↦ ρ x q) hcomm
    simpa only [map_mul, hγ j hj, Equiv.Perm.mul_apply, C] using hmap
  have hs01 (q : Fin 5) : C (Equiv.swap 0 1 q) = Equiv.swap 0 1 (C q) :=
    hfixed 18 (by decide) (by decide) q
  have hs12 (q : Fin 5) : C (Equiv.swap 1 2 q) = Equiv.swap 1 2 (C q) :=
    hfixed 17 (by decide) (by decide) q
  have hs23 (q : Fin 5) : C (Equiv.swap 2 3 q) = Equiv.swap 2 3 (C q) :=
    hfixed 16 (by decide) (by decide) q
  have hs34 (q : Fin 5) : C (Equiv.swap 3 4 q) = Equiv.swap 3 4 (C q) :=
    hfixed 15 (by decide) (by decide) q
  have hzero : ∀ q : Fin 5, q = Equiv.swap 1 2 q → q = Equiv.swap 2 3 q →
      q = Equiv.swap 3 4 q → q = 0 := by decide +kernel
  have h0 : C 0 = 0 := hzero (C 0) (hs12 0) (hs23 0) (hs34 0)
  have h1 : C 1 = 1 := by simpa only [Equiv.swap_apply_left, h0] using hs01 0
  have h2 : C 2 = 2 := by simpa only [Equiv.swap_apply_left, h1] using hs12 1
  have h3 : C 3 = 3 := by simpa only [Equiv.swap_apply_left, h2] using hs23 2
  have h4 : C 4 = 4 := by simpa only [Equiv.swap_apply_left, h3] using hs34 3
  have hC : ρ c = 1 := by
    change C = 1
    apply Equiv.ext
    intro q
    fin_cases q
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  have hbad := congrArg (fun x : Fibre ↦ ρ x 1) (hc 0)
  change ρ (referenceMeridianEndpoint 0 (poweredAppendixClasses 0)) 1 = _ at hbad
  simp only [map_mul, map_inv, hC, one_mul, inv_inv] at hbad
  apply (by decide : (2 : Fin 5) ≠ 1)
  rw [← hwords.1]
  refine hbad.trans ?_
  simpa only [map_mul, map_inv, hC, one_mul, inv_inv] using hwords.2

#print axioms powered_meridian_interval_word_sign_check_aux

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianMotion
