module

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseE2MarkingDefs
import HodgeLean.Foundations.Program.G34Native.PrintedRankOneReflection
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheetDefs
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlitsChecks
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlitsProofs
import HodgeLean.Foundations.Program.ComponentTransportNormalizedPathAffine

public section

noncomputable section

open Set Topology Metric HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseE2Marking

open MarkedFullBaseGlobalSheet (centreCover centreIndex centreInfinity referenceParameter)
open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses)

local notation "Dref" => centreCover referenceParameter
local notation "yref" => centreInfinity referenceParameter

set_option quotPrecheck false in
local notation "exported" =>
  (centreIndex referenceParameter).suppliedCover (by decide : 2 ≤ 20)
    printedMonodromy_nielsen printedMonodromy_nontrivial
    (MarkedFullBaseGlobalSheet.MarkedFullBaseGlobalSheetDefs.centrePresentation referenceParameter)

open MarkedFullBaseTransportedSlits
  (integerKnotChart rescaleRay rescaleRay_left rescaleRay_right
    poweredReferenceRealChart poweredReferenceSphereChart poweredReferenceSphereChart_branch
    referenceParameter_coordinate)

private theorem knotChart_joint {U : Type*} [TopologicalSpace U]
    (b : U → ℕ → ℝ) (hb : ∀ i, Continuous (fun u ↦ b u i))
    (n : ℕ) (hstep : ∀ u i, i < n → b u i < b u (i + 1)) :
    let K (u : U) := (integerKnotChart (b u) n (hstep u)).val
    Continuous (fun v : U × ℝ ↦ K v.1 v.2) ∧
      Continuous (fun v : U × ℝ ↦ (K v.1).symm v.2) := by
  induction n with
  | zero =>
    exact ⟨continuous_snd.add ((hb 0).comp continuous_fst),
      continuous_snd.sub ((hb 0).comp continuous_fst)⟩
  | succ n ih =>
    let step (u : U) (i : ℕ) (hi : i < n) := hstep u i (Nat.lt_succ_of_lt hi)
    let K (u : U) := (integerKnotChart (b u) n (step u)).val
    obtain ⟨hc, hci⟩ := ih step
    let a (u : U) := b u n
    let d (u : U) := K u ((n + 1 : ℕ) : ℝ) - a u
    let r (u : U) := (b u (n + 1) - a u) / d u
    have hd (u : U) : 0 < d u := by
      apply sub_pos.mpr
      have prop := (integerKnotChart (b u) n (step u)).property
      exact (prop.2 n le_rfl).symm.trans_lt (prop.1 (by exact_mod_cast Nat.lt_succ_self n))
    have hca : Continuous a := hb n
    have hcd : Continuous d :=
      (hc.comp (continuous_id.prodMk continuous_const)).sub hca
    have hcr : Continuous r := ((hb (n + 1)).sub hca).div hcd (fun u ↦ (hd u).ne')
    have hr (u : U) : r u ≠ 0 := (div_pos (sub_pos.mpr (hstep u n (Nat.lt_succ_self _)))
      (hd u)).ne'
    have ray {x m : U × ℝ → ℝ} (hx : Continuous x) (hm : Continuous m) :
        Continuous (fun v ↦ rescaleRay (a v.1) (m v) (x v)) :=
      (hx.min (hca.comp continuous_fst)).add
        (hm.mul ((hx.sub (hca.comp continuous_fst)).max continuous_const))
    exact ⟨ray hc (hcr.comp continuous_fst), hci.comp (continuous_fst.prodMk
      (ray continuous_snd ((hcr.inv₀ hr).comp continuous_fst)))⟩

private theorem knotChart_identity (b : ℕ → ℝ) (n : ℕ)
    (hstep : ∀ i < n, b i < b (i + 1)) (h : ∀ i ≤ n, b i = i) (x : ℝ) :
    (integerKnotChart b n hstep).val x = x := by
  induction n generalizing x with
  | zero =>
    change x + b 0 = x
    rw [h 0 le_rfl, Nat.cast_zero, add_zero]
  | succ n ih =>
    let step (i : ℕ) (hi : i < n) := hstep i (Nat.lt_succ_of_lt hi)
    let K := (integerKnotChart b n step).val
    have hk (z : ℝ) : K z = z := ih step (fun i hi ↦ h i (Nat.le_succ_of_le hi)) z
    change rescaleRay (b n) ((b (n + 1) - b n) /
      (K ((n + 1 : ℕ) : ℝ) - b n)) (K x) = x
    rw [hk, hk, h n (Nat.le_succ n), h (n + 1) le_rfl, div_self]
    · rcases le_total x (n : ℝ) with hx | hx
      · exact rescaleRay_left hx
      · rw [rescaleRay_right hx, one_mul]
        ring
    · exact sub_ne_zero.mpr (by exact_mod_cast (Nat.succ_ne_self n))

private theorem realKnot_sphere_symm_joint
    (K : unitInterval → ℝ ≃ₜ ℝ)
    (hK : Continuous (fun v : unitInterval × ℝ ↦ K v.1 v.2))
    (hKi : Continuous (fun v : unitInterval × ℝ ↦ (K v.1).symm v.2)) :
    Continuous (fun v : unitInterval × OnePoint ℂ ↦
      ((Complex.equivRealProdCLM.toHomeomorph.trans
        (((K v.1).prodCongr (Homeomorph.refl ℝ)).trans
          Complex.equivRealProdCLM.symm.toHomeomorph)).onePointCongr).symm v.2) := by
  let A (u : unitInterval) (z : ℂ) : ℂ := ⟨K u z.re, z.im⟩
  let B (u : unitInterval) (z : ℂ) : ℂ := ⟨(K u).symm z.re, z.im⟩
  change Continuous (fun v : unitInterval × OnePoint ℂ ↦ OnePoint.map (B v.1) v.2)
  apply rtc_uniform_proper_lift B
  · exact Complex.equivRealProdCLM.symm.continuous.comp
      ((hKi.comp (continuous_fst.prodMk (Complex.continuous_re.comp continuous_snd))).prodMk
        (Complex.continuous_im.comp continuous_snd))
  intro R
  have hc : Continuous (fun v : unitInterval × ℂ ↦ A v.1 v.2) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      ((hK.comp (continuous_fst.prodMk (Complex.continuous_re.comp continuous_snd))).prodMk
        (Complex.continuous_im.comp continuous_snd))
  have hcompact : IsCompact ((univ : Set unitInterval) ×ˢ closedBall (0 : ℂ) R) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨M + 1, fun u z hz ↦ ?_⟩
  by_contra! h
  have hh := hM (u, B u z) ⟨mem_univ _, by simpa only [Metric.mem_closedBall, dist_zero_right] using h⟩
  have he : A u (B u z) = z := Complex.ext ((K u).apply_symm_apply z.re) rfl
  rw [he] at hh
  linarith

local notation "RootExponent" => markedRootPlumbingExponent
local notation "RootSlit" =>
  marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood RootExponent)

private def referenceSlitTarget : ↥RootSlit :=
  ⟨fun j ↦ (markedRootPlumbingRadius : ℂ) * referenceParameter.val j,
    marked_root_plumbing_radius_mem RootExponent referenceParameter
      marked_root_plumbing_reference_pos⟩

@[irreducible] private def referenceSlitPath :
    Path (markedPlumbingBaseReference RootExponent) referenceSlitTarget :=
  markedPlumbingSlitPath RootExponent (markedPlumbingBaseReference RootExponent).property
    referenceSlitTarget

private theorem referenceSlitPath_apply (u : unitInterval) (i : Fin 17) :
    (referenceSlitPath u).val i =
      Path.segment (1 : Fin 17 → ℂ) referenceSlitTarget.val u i := by
  rw [referenceSlitPath]
  rfl

@[irreducible] private def referenceSlitPosition (u : unitInterval) (j : Fin 20) : ℂ :=
  MarkedPlumbingAtlasDefs.plumbingPosition (fun i ↦ (referenceSlitPath u).val i ^ RootExponent i)
    j.val (MarkedPlumbingAtlasDefs.plumbingChain j)

private theorem referenceSlitPosition_continuous (j : Fin 20) :
    Continuous (fun u ↦ referenceSlitPosition u j) := by
  have hscale : Continuous (fun u : unitInterval ↦
      fun i : Fin 17 ↦ (referenceSlitPath u).val i ^ RootExponent i) := by
    apply continuous_pi
    intro i
    have hcoord : Continuous (fun u : unitInterval ↦ (referenceSlitPath u).val i) :=
      ((continuous_apply i).comp continuous_subtype_val).comp referenceSlitPath.continuous
    exact hcoord.pow _
  unfold referenceSlitPosition
  exact (MarkedPlumbingAtlasDefs.plumbingPosition_continuous j.val
    (MarkedPlumbingAtlasDefs.plumbingChain j)).comp hscale

private theorem referenceSlitPosition_branch (u : unitInterval) (j : Fin 20) :
    (referenceSlitPosition u j : OnePoint ℂ) =
      markedPlumbingBaseBranches RootExponent (referenceSlitPath u) j := by
  rw [referenceSlitPosition]
  rfl

private theorem referenceSlitPosition_zero (j : Fin 20) :
    referenceSlitPosition 0 j = j.val := by
  apply OnePoint.coe_injective
  exact (referenceSlitPosition_branch 0 j).trans
    ((congrArg (fun v ↦ markedPlumbingBaseBranches RootExponent v j)
      (referenceSlitPath.source : referenceSlitPath 0 =
        markedPlumbingBaseReference RootExponent)).trans
      (congrFun (marked_plumbing_base_branches_reference RootExponent) j))

private theorem referenceSlitPosition_real (u : unitInterval) (j : Fin 20) :
    (referenceSlitPosition u j).im = 0 := by
  have hcoord (i : Fin 17) : ((referenceSlitPath u).val i).im = 0 := by
    rw [referenceSlitPath_apply]
    have ht : (referenceSlitTarget.val i).im = 0 := by
      change ((1 : ℂ) * referenceParameter.val i).im = 0
      rw [one_mul, referenceParameter_coordinate, Complex.ofReal_im]
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module, Pi.add_apply,
      Pi.smul_apply, Pi.one_apply, Complex.add_im, Complex.smul_im, Complex.one_im, ht,
      smul_zero, add_zero]
  have hscale (i : Fin 17) : ((referenceSlitPath u).val i ^ RootExponent i).im = 0 := by
    have he : (referenceSlitPath u).val i = Complex.ofReal ((referenceSlitPath u).val i).re :=
      Complex.ext rfl (hcoord i)
    rw [he, ← Complex.ofReal_pow, Complex.ofReal_im]
  have hcenter (i : Fin 17) : (MarkedPlumbingAtlasDefs.plumbingCenter i).im = 0 := by
    simp [MarkedPlumbingAtlasDefs.plumbingCenter]
  rw [referenceSlitPosition]
  induction MarkedPlumbingAtlasDefs.plumbingChain j with
  | nil => exact Complex.natCast_im _
  | cons i tail ih =>
    simp only [MarkedPlumbingAtlasDefs.plumbingPosition, Complex.add_im,
      Complex.mul_im, Complex.sub_im, hcenter, hscale, ih, sub_zero, mul_zero,
      zero_mul, add_zero]

private theorem referenceSlitPosition_strictMono (u : unitInterval) :
    StrictMono (fun j ↦ (referenceSlitPosition u j).re) := by
  intro i j hij
  by_contra! hle
  let diff (v : unitInterval) := (referenceSlitPosition v j).re - (referenceSlitPosition v i).re
  let D (v : ℝ) := diff (projIcc 0 1 zero_le_one v)
  have hD : Continuous D := ((Complex.continuous_re.comp (referenceSlitPosition_continuous j)).sub
    (Complex.continuous_re.comp (referenceSlitPosition_continuous i))).comp continuous_projIcc
  have hD₀ : 0 ≤ D 0 := by
    change 0 ≤ diff (projIcc 0 1 zero_le_one (0 : ℝ))
    have hp : projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : unitInterval) :=
      projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one)
    rw [hp]
    dsimp only [diff]
    rw [referenceSlitPosition_zero, referenceSlitPosition_zero, Complex.natCast_re,
      Complex.natCast_re, sub_nonneg]
    exact_mod_cast hij.le
  have hDu : D u.val ≤ 0 := by
    change diff (projIcc 0 1 zero_le_one u.val) ≤ 0
    rw [projIcc_of_mem zero_le_one u.property]
    exact sub_nonpos.mpr hle
  obtain ⟨v, _, hv⟩ := intermediate_value_Icc' u.property.1
    hD.continuousOn ⟨hDu, hD₀⟩
  let w := projIcc 0 1 zero_le_one v
  have he : referenceSlitPosition w j = referenceSlitPosition w i :=
    Complex.ext (sub_eq_zero.mp hv)
      ((referenceSlitPosition_real w j).trans (referenceSlitPosition_real w i).symm)
  exact hij.ne (markedPlumbingBaseBranches_injective RootExponent (referenceSlitPath w)
    ((referenceSlitPosition_branch w i).symm.trans
      ((congrArg OnePoint.some he.symm).trans (referenceSlitPosition_branch w j))))

private theorem referenceExportChartHomotopy_of_family
    (F : C(unitInterval × ↥(Set.range (markedPlumbingBaseBranches RootExponent
      (markedPlumbingBaseReference RootExponent)))ᶜ, (Dref).puncturedBase))
    (hf : ∀ z, (F (1, z) : OnePoint ℂ) =
      ((markedPlumbingBaseChart RootExponent).move referenceSlitTarget z : OnePoint ℂ))
    (hg : ∀ z, (F (0, z) : OnePoint ℂ) = poweredReferenceSphereChart z.val) :
    ReferenceExportChartHomotopy := by
  let atTime (u : unitInterval) := F.comp
    ⟨fun z ↦ (u, z), continuous_const.prodMk continuous_id⟩
  have H : (atTime 0).Homotopy (atTime 1) :=
    { F with
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl }
  unfold ReferenceExportChartHomotopy
  exact ⟨atTime 1, atTime 0, hf, hg, ⟨H.symm⟩⟩

private theorem referenceExportChartHomotopy_of_sphere
    (S : unitInterval → OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hknot : ∀ u j, S u (AppendixAffineCut.affineBranch j) =
      markedPlumbingBaseBranches RootExponent (referenceSlitPath u) j)
    (hzero : ∀ z, S 0 z = z)
    (hone : S 1 = poweredReferenceSphereChart)
    (hS : Continuous (fun v : unitInterval × OnePoint ℂ ↦ (S v.1).symm v.2)) :
    ReferenceExportChartHomotopy := by
  let e := RootExponent
  let b₀ := markedPlumbingBaseReference e
  let T := markedPlumbingBaseChart e
  let t := referenceSlitTarget
  let p := referenceSlitPath
  let X := ↥(Set.range (markedPlumbingBaseBranches e b₀))ᶜ
  let W (v : unitInterval × X) :=
    S 1 ((S v.1).symm ((T.move (p v.1) v.2).val))
  have havoid (v : unitInterval × X) : W v ∉ Set.range (Dref).branch := by
    rintro ⟨j, hj⟩
    rw [← poweredReferenceSphereChart_branch j, ← hone] at hj
    have he := (S 1).injective hj
    apply (T.move (p v.1) v.2).property
    exact ⟨j, (hknot v.1 j).symm.trans
      ((congrArg (S v.1) he).trans ((S v.1).apply_symm_apply _))⟩
  have hmove : Continuous (fun v : unitInterval × X ↦ (T.move (p v.1) v.2).val) := by
    have h := (continuous_snd.comp continuous_subtype_val).comp
      (T.chart.continuous.comp ((p.continuous.comp continuous_fst).prodMk continuous_snd))
    exact h.congr fun v ↦
      (congrArg (fun q ↦ q.val.2) (T.chart_fibre (p v.1) v.2)).symm
  have hW : Continuous W := (S 1).continuous.comp (hS.comp
    (continuous_fst.prodMk hmove))
  let F : C(unitInterval × X, (Dref).puncturedBase) :=
    ⟨fun v ↦ ⟨W v, havoid v⟩, hW.subtype_mk _⟩
  have hf (z : X) : (F (1, z) : OnePoint ℂ) = (T.move t z).val := by
    change S 1 ((S 1).symm ((T.move (p 1) z).val)) = (T.move t z).val
    rw [(S 1).apply_symm_apply, p.target]
  have hg (z : X) : (F (0, z) : OnePoint ℂ) = poweredReferenceSphereChart z.val := by
    change S 1 ((S 0).symm ((T.move (p 0) z).val)) = _
    have hm : (T.move (p 0) z).val = z.val := by
      rw [p.source, T.move_reference]
    have hs : (S 0).symm z.val = z.val :=
      (hzero ((S 0).symm z.val)).symm.trans ((S 0).apply_symm_apply z.val)
    calc
      S 1 ((S 0).symm ((T.move (p 0) z).val)) = S 1 ((S 0).symm z.val) :=
        congrArg (fun w ↦ S 1 ((S 0).symm w)) hm
      _ = S 1 z.val := congrArg (S 1) hs
      _ = poweredReferenceSphereChart z.val :=
        congrArg (fun G : OnePoint ℂ ≃ₜ OnePoint ℂ ↦ G z.val) hone
  exact referenceExportChartHomotopy_of_family F hf hg

set_option maxHeartbeats 400000 in
/-- Compare both reference charts in the powered complement.
Source: `ReferenceExportChartHomotopy`. -/
theorem reference_export_chart_homotopy_aux : ReferenceExportChartHomotopy :=
  by
    let e := RootExponent
    let t := referenceSlitTarget
    let p := referenceSlitPath
    let pos := referenceSlitPosition
    have hb (u : unitInterval) (j : Fin 20) :
        (pos u j : OnePoint ℂ) = markedPlumbingBaseBranches e (p u) j :=
      referenceSlitPosition_branch u j
    let b (u : unitInterval) (i : ℕ) := (pos u (Fin.ofNat 20 i)).re
    have hstep (u : unitInterval) (i : ℕ) (hi : i < 19) : b u i < b u (i + 1) := by
      apply referenceSlitPosition_strictMono u
      change i % 20 < (i + 1) % 20
      rw [Nat.mod_eq_of_lt (by omega : i < 20),
        Nat.mod_eq_of_lt (by omega : i + 1 < 20)]
      omega
    let K (u : unitInterval) := (integerKnotChart (b u) 19 (hstep u)).val
    let S (u : unitInterval) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
      (Complex.equivRealProdCLM.toHomeomorph.trans
        (((K u).prodCongr (Homeomorph.refl ℝ)).trans
          Complex.equivRealProdCLM.symm.toHomeomorph)).onePointCongr
    have hknot (u : unitInterval) (j : Fin 20) :
        S u (AppendixAffineCut.affineBranch j) = markedPlumbingBaseBranches e (p u) j := by
      rw [← hb]
      apply congrArg OnePoint.some
      apply Complex.ext
      · change K u (j.val : ℂ).re = (pos u j).re
        rw [Complex.natCast_re, (integerKnotChart (b u) 19 (hstep u)).property.2 _ (by omega)]
        exact congrArg (fun k ↦ (pos u k).re) (Fin.ext (Nat.mod_eq_of_lt j.isLt))
      · change (j.val : ℂ).im = (pos u j).im
        rw [Complex.natCast_im, referenceSlitPosition_real]
    have hzero (z : OnePoint ℂ) : S 0 z = z := by
      induction z using OnePoint.rec with
      | infty => rfl
      | coe z =>
        apply congrArg OnePoint.some
        apply Complex.ext
        · change K 0 z.re = z.re
          apply knotChart_identity
          intro i hi
          change (referenceSlitPosition 0 (Fin.ofNat 20 i)).re = i
          rw [referenceSlitPosition_zero, Complex.natCast_re]
          exact congrArg Nat.cast (Nat.mod_eq_of_lt (by omega : i < 20))
        · rfl
    have htarget : b 1 = MarkedFullBaseTransportedSlits.poweredReferenceKnot := by
      funext i
      change (pos 1 (Fin.ofNat 20 i)).re = _
      have he (j : Fin 20) : pos 1 j = MarkedFullBaseChart.position referenceParameter j := by
        apply OnePoint.coe_injective
        rw [hb, p.target]
        rfl
      exact congrArg Complex.re (he _)
    have hone : S 1 = poweredReferenceSphereChart := by
      have hk : K 1 = poweredReferenceRealChart := by
        change (integerKnotChart (b 1) 19 (hstep 1)).val = _
        generalize hstep 1 = hs
        revert hs
        rw [htarget]
        intro hs
        rfl
      change (Complex.equivRealProdCLM.toHomeomorph.trans
        (((K 1).prodCongr (Homeomorph.refl ℝ)).trans
          Complex.equivRealProdCLM.symm.toHomeomorph)).onePointCongr = _
      rw [hk]
      rfl
    have hcb (i : ℕ) : Continuous (fun u ↦ b u i) :=
      Complex.continuous_re.comp (referenceSlitPosition_continuous (Fin.ofNat 20 i))
    obtain ⟨hK, hKi⟩ := knotChart_joint b hcb 19 hstep
    have hS : Continuous (fun v : unitInterval × OnePoint ℂ ↦ (S v.1).symm v.2) :=
      realKnot_sphere_symm_joint K hK hKi
    exact referenceExportChartHomotopy_of_sphere S hknot hzero hone hS

private theorem rebase_homotopy {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : f.Homotopy g) {x₀ : X} {y z : Y}
    (hy : g x₀ = y) (hz : f x₀ = z) (x : FundamentalGroup X x₀) :
    let a := (H.symm.evalAt x₀).cast hy.symm hz.symm
    FundamentalGroup.fromPath
      (((Path.Homotopic.Quotient.mk a).trans (FundamentalGroup.mapOfEq f hz x).asHom).trans
        (Path.Homotopic.Quotient.mk a).symm) = FundamentalGroup.mapOfEq g hy x := by
  let a := (H.symm.evalAt x₀).cast hy.symm hz.symm
  let rebase : FundamentalGroup Y z → FundamentalGroup Y y := fun w ↦
    FundamentalGroup.fromPath
      (((Path.Homotopic.Quotient.mk a).trans w.asHom).trans
        (Path.Homotopic.Quotient.mk a).symm)
  change rebase (FundamentalGroup.mapOfEq f hz x) = FundamentalGroup.mapOfEq g hy x
  obtain ⟨p, hp⟩ := Quotient.exists_rep x.asHom
  have hp' : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) =
      x := congrArg FundamentalGroup.fromPath hp
  refine (congrArg (fun x ↦ rebase (FundamentalGroup.mapOfEq f hz x)) hp'.symm).trans
    (Eq.trans ?_ (congrArg (FundamentalGroup.mapOfEq g hy) hp'))
  simp only [rebase, FundamentalGroup.mapOfEq_apply, FundamentalGroup.fromPath,
    ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_cast]
  change FundamentalGroup.fromPath
    (((Path.Homotopic.Quotient.mk a).trans
      (Path.Homotopic.Quotient.mk ((p.map f.continuous).cast hz.symm hz.symm))).trans
      (Path.Homotopic.Quotient.mk a).symm) =
    FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((p.map g.continuous).cast hy.symm hy.symm))
  apply congrArg FundamentalGroup.fromPath
  let P := (p.map f.continuous).cast hz.symm hz.symm
  let Q := (p.map g.continuous).cast hy.symm hy.symm
  have hl : ((p.map g.continuous).trans (H.symm.evalAt x₀)).cast hy.symm hz.symm =
      Q.trans a := by ext u; rfl
  have hr : ((H.symm.evalAt x₀).trans (p.map f.continuous)).cast hy.symm hz.symm =
      a.trans P := by ext u; rfl
  have hs := (Path.Homotopic.map_trans_evalAt H.symm p).pathCast hy.symm hz.symm
  rw [hl, hr] at hs
  have hs' := Path.Homotopic.Quotient.eq.mpr hs
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at hs'
  rw [← hs', Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]


set_option maxHeartbeats 400000 in
/-- Rebase the retained generators using the homotopy evaluated at their common basepoint.
Source: `appendix_source_classes_compare` and `Path.Homotopic.map_trans_evalAt`. -/
theorem reference_export_reversed_classes_aux (h : ReferenceExportChartHomotopy) :
    ∃ a : Path.Homotopic.Quotient yref (exported).2.y,
      ∀ j : Fin 20,
        FundamentalGroup.fromPath (((a.trans ((exported).2.gamma j.rev).asHom).trans a.symm)) =
          poweredAppendixClasses j :=
  by
    let e := markedRootPlumbingExponent
    let t := (⟨fun j ↦ (markedRootPlumbingRadius : ℂ) * referenceParameter.val j,
      marked_root_plumbing_radius_mem e referenceParameter
        marked_root_plumbing_reference_pos⟩ :
      ↥(marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e)))
    let T := markedPlumbingBaseChart e
    let R := markedPlumbingReferencePresentation e
    let d := (exported).2
    obtain ⟨f, g, hf, hg, ⟨H⟩⟩ := h
    have hsourceBranch : markedPlumbingBaseBranches e (markedPlumbingBaseReference e) =
        AppendixAffineCut.affineBranch := marked_plumbing_base_branches_reference e
    have hgData (B : Fin 20 → OnePoint ℂ)
        (hB : B = AppendixAffineCut.affineBranch)
        (y : ↥(Set.range B)ᶜ) (γ : Fin 20 → FundamentalGroup _ y)
        (hs : MarkedCoverSlitPresentation.ReferenceSlits (Set.range B) y
          (fun j ↦ γ j.rev))
        (g₀ : C(↥(Set.range B)ᶜ, (Dref).puncturedBase))
        (h₀ : ∀ z, (g₀ z : OnePoint ℂ) =
          MarkedFullBaseTransportedSlits.poweredReferenceSphereChart z.val) :
        ∃ hy : g₀ y = yref, ∀ j, FundamentalGroup.mapOfEq g₀ hy (γ j) =
          poweredAppendixClasses j := by
      subst B
      have heq : g₀ = ⟨MarkedFullBaseTransportedSlits.poweredReferencePuncturedChart,
          MarkedFullBaseTransportedSlits.poweredReferencePuncturedChart.continuous⟩ :=
        ContinuousMap.ext fun z ↦ Subtype.ext (h₀ z)
      subst g₀
      exact MarkedFullBaseTransportedSlits.appendix_source_classes_compare y γ hs
    have hslits :
        MarkedCoverSlitPresentation.ReferenceSlits _ R.y
          (fun j ↦ R.gamma j.rev.rev) := by
      simp only [Fin.rev_rev]
      let D := markedPrintedCover printedCoverBase
      let hB : D.branch = markedPlumbingBaseBranches e (markedPlumbingBaseReference e) :=
        (markedPrintedCover_marking printedCoverBase).2.trans hsourceBranch.symm
      have castSlits (B : Fin 20 → OnePoint ℂ) (he : D.branch = B) :
          let S : OrderedBranchPresentation B := he ▸
            ⟨markedPlumbingReferenceCoverData.y, markedPlumbingReferenceCoverData.gamma,
              markedPlumbingReferenceCoverData.prod_eq, markedPlumbingReferenceCoverData.universal,
              markedPlumbingReferenceCoverData.lassos,
              markedPlumbingReferenceCoverData.lasso_class⟩
          MarkedCoverSlitPresentation.ReferenceSlits (Set.range B) S.y S.gamma := by
        subst B
        exact markedPlumbingReferenceCoverData.presentation
      exact castSlits _ hB
    obtain ⟨hy, hclasses⟩ := hgData _ hsourceBranch R.y (fun j ↦ R.gamma j.rev)
      hslits g hg
    have hfData :
        ∃ hz : f R.y = d.y, ∀ j, FundamentalGroup.mapOfEq f hz (R.gamma j) =
          d.gamma j := by
      change ∃ hz : f R.y =
          (MarkedFullBaseGlobalSheet.MarkedFullBaseGlobalSheetDefs.centrePresentation
            referenceParameter).y, ∀ j, FundamentalGroup.mapOfEq f hz (R.gamma j) =
          (MarkedFullBaseGlobalSheet.MarkedFullBaseGlobalSheetDefs.centrePresentation
            referenceParameter).gamma j
      rw [MarkedFullBaseGlobalSheet.MarkedFullBaseGlobalSheetDefs.centrePresentation,
        dite_eq_left (rfl : referenceParameter = referenceParameter)]
      have hf' : f = (⟨T.move t, (T.move t).continuous⟩ :
          C(_, (Dref).puncturedBase)) :=
        ContinuousMap.ext fun z ↦ Subtype.ext (hf z)
      subst f
      refine ⟨rfl, fun j ↦ ?_⟩
      exact (show FundamentalGroup.mapOfEq
          (⟨T.move t, (T.move t).continuous⟩ : C(_, ↥(Set.range
            (markedPlumbingBaseBranches e t))ᶜ)) rfl (R.gamma j) =
          R.mappedGamma (t := t) T j from by
        rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
        rfl)
    obtain ⟨hz, hretained⟩ := hfData
    let a := (H.symm.evalAt R.y).cast hy.symm hz.symm
    refine ⟨Path.Homotopic.Quotient.mk a, fun j ↦ ?_⟩
    let rebase : FundamentalGroup _ d.y → FundamentalGroup _ yref := fun x ↦
      FundamentalGroup.fromPath
        (((Path.Homotopic.Quotient.mk a).trans x.asHom).trans
          (Path.Homotopic.Quotient.mk a).symm)
    change rebase (d.gamma j.rev) = poweredAppendixClasses j
    refine (congrArg rebase (hretained j.rev).symm).trans
      (Eq.trans ?_ (hclasses j))
    exact rebase_homotopy H hy hz (R.gamma j.rev)

#print axioms reference_export_chart_homotopy_aux
#print axioms reference_export_reversed_classes_aux

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseE2Marking
