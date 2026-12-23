module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedActualPoweredMeridianDefs

import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianMotionChecks
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlitsChecks
import all HodgeLean.Foundations.Program.G34Native.MarkedPhiMeridianTorusProofs
import all HodgeLean.Foundations.Program.G34Native.MarkedCompactTotalCovering
import Mathlib.Analysis.Convex.Contractible

public section

noncomputable section

open Set HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native

open MarkedActualPoweredMeridian (plumbingMap)
open MarkedFullBaseGlobalSheet (centreCover centreInfinity referenceParameter)
open MarkedFullBaseMeridianMotion (referenceSweep)
open MarkedFullBaseDescent (infinitySection)
open MarkedCompactTotal (printed_fibre_monodromy_agreement_actual printedCommonWindowFamily)

local notation "loopAt" j =>
  (boundary_loop (fun _ ↦ markedRootPlumbingReference) j)

namespace MarkedActualPoweredMeridianProofs

open scoped UpperHalfPlane
open MarkedFullBaseTransportedSlits (horizontalReferenceMeridian)
open MarkedFullBaseGlobalSheet (referenceConfiguration sheetSubgroup)

private theorem loop_horizontal (j : Fin 17) :
    (loopAt j).Homotopic (horizontalReferenceMeridian j) := by
  letI : SimplyConnectedSpace (Fin 17 → ℍ) := boundary_cover_simplyConnected 17
  unfold boundary_loop horizontalReferenceMeridian
  exact ((SimplyConnectedSpace.paths_homotopic _
    (meridianHorizontal (fun _ ↦ markedRootPlumbingReference) j)).map
      (boundary_cover 17)).pathCast rfl
      (boundary_cover_deck j (fun _ ↦ markedRootPlumbingReference)).symm

private theorem square_edges {X : Type*} [TopologicalSpace X]
    (f : C(unitInterval × unitInterval, X))
    (a b : X) (h00 : a = f (0, 0)) (h01 : a = f (0, 1))
    (h10 : b = f (1, 0)) (h11 : b = f (1, 1))
    (s : Path a b) (p : Path b b) (q : Path a a)
    (hs : ∀ t, s t = f (t, 0)) (hs' : ∀ t, s t = f (t, 1))
    (hp : ∀ t, p t = f (1, t)) (hq : ∀ t, q t = f (0, t)) :
    Path.Homotopic.Quotient.mk ((s.trans p).trans s.symm) =
      Path.Homotopic.Quotient.mk q := by
  letI : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩
  let d : Path (0 : unitInterval) 1 := ⟨⟨id, continuous_id⟩, rfl, rfl⟩
  let bottom := d.prod (Path.refl (0 : unitInterval))
  let top := d.prod (Path.refl (1 : unitInterval))
  let left := (Path.refl (0 : unitInterval)).prod d
  let right := (Path.refl (1 : unitInterval)).prod d
  have hb : (bottom.map f.continuous).cast h00 h10 = s := Path.ext (funext fun t ↦ (hs t).symm)
  have ht : (top.map f.continuous).cast h01 h11 = s := Path.ext (funext fun t ↦ (hs' t).symm)
  have hl : (left.map f.continuous).cast h00 h01 = q := Path.ext (funext fun t ↦ (hq t).symm)
  have hr : (right.map f.continuous).cast h10 h11 = p := Path.ext (funext fun t ↦ (hp t).symm)
  have h : (s.trans p).Homotopic (q.trans s) := by
    have h₁ := ((SimplyConnectedSpace.paths_homotopic
      (bottom.trans right) (left.trans top)).map f).pathCast h00 h11
    have hbr : ((bottom.trans right).map f.continuous).cast h00 h11 = s.trans p := by
      rw [Path.map_trans, Path.cast_trans _ _ h00 h10 h11, hb, hr]
    have hlt : ((left.trans top).map f.continuous).cast h00 h11 = q.trans s := by
      rw [Path.map_trans, Path.cast_trans _ _ h00 h01 h11, hl, ht]
    exact hbr ▸ hlt ▸ h₁
  have hpath : Path.Homotopic.Quotient.mk (s.trans p) =
      Path.Homotopic.Quotient.mk (q.trans s) := Quotient.sound h
  rw [Path.Homotopic.Quotient.mk_trans, hpath, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

set_option maxHeartbeats 400000 in
private theorem radial_stem_braid :
    ∃ stem : Path marked_plumbing_basepoint (plumbingMap referenceParameter),
      (∀ t k, (stem t).val.val k =
        (1 - (t : ℝ) : ℂ) + (t : ℝ) * (plumbingMap referenceParameter).val.val k) ∧
      ∀ j : Fin 17,
        let p := (loopAt j).map (marked_plumbing_configuration.comp plumbingMap).continuous
        let s := stem.map marked_plumbing_configuration.continuous
        Path.Homotopic.Quotient.mk ((s.trans p).trans s.symm) =
          FundamentalGroup.toPath ((markedPhiPositiveBraid j) ^ markedRootPlumbingExponent j) := by
  let q := (plumbingMap referenceParameter).val.val
  let r (k : Fin 17) : ℝ := (referenceParameter.val k).re ^ markedRootPlumbingExponent k
  have hreal (k : Fin 17) : referenceParameter.val k = ((referenceParameter.val k).re : ℂ) := by
    change Complex.exp (2 * (Real.pi : ℂ) * Complex.I * Complex.I / (1 : ℝ)) = _
    change Complex.exp (2 * (Real.pi : ℂ) * Complex.I * Complex.I / (1 : ℝ)) =
      ((Complex.exp (2 * (Real.pi : ℂ) * Complex.I * Complex.I / (1 : ℝ))).re : ℂ)
    rw [Complex.ofReal_one, div_one, mul_assoc (2 * (Real.pi : ℂ)), Complex.I_mul_I]
    have he : (2 * (Real.pi : ℂ)) * (-1) = ((-(2 * Real.pi) : ℝ) : ℂ) := by
      push_cast
      ring
    change Complex.exp (2 * (Real.pi : ℂ) * (-1)) =
      ((Complex.exp (2 * (Real.pi : ℂ) * (-1))).re : ℂ)
    rw [he]
    exact (Complex.ofReal_exp_ofReal_re _).symm
  have hq (k : Fin 17) : q k = (r k : ℂ) := by
    change ((markedRootPlumbingRadius : ℂ) * referenceParameter.val k) ^
      markedRootPlumbingExponent k = _
    rw [markedRootPlumbingRadius, Complex.ofReal_one, one_mul, hreal k]
    exact (Complex.ofReal_pow _ _).symm
  have hr (k : Fin 17) : 0 < r k :=
    pow_pos (marked_root_plumbing_reference_pos k) _
  have hr₁ (k : Fin 17) : r k ≤ 1 := by
    have hn : ‖referenceParameter.val k‖ ≤ 1 := (referenceParameter.property k).2.le
    rw [hreal k, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (marked_root_plumbing_reference_pos k)] at hn
    exact pow_le_one₀ (marked_root_plumbing_reference_pos k).le hn
  let R (t : unitInterval) (k : Fin 17) : ℝ := (1 - (t : ℝ)) + (t : ℝ) * r k
  have hR (t : unitInterval) (k : Fin 17) : 0 < R t k := by
    dsimp only [R]
    nlinarith [t.property.2, t.property.1, hr k, mul_nonneg (sub_nonneg.mpr t.property.2)
      (sub_nonneg.mpr (hr₁ k))]
  have hR₁ (t : unitInterval) (k : Fin 17) : R t k ≤ 1 := by
    dsimp only [R]
    nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr (hr₁ k))]
  let Q := {v : marked_plumbing_neighborhood // ∀ k, v.val k ≠ 0}
  let fill (g : C(unitInterval × unitInterval, Fin 17 → ℂ))
      (hg : ∀ t k, ‖g t k‖ ≤ 1) (hn : ∀ t k, g t k ≠ 0) :
      C(unitInterval × unitInterval, Q) :=
    ⟨fun t ↦ ⟨⟨g t, Set.mem_iInter.mpr (fun k ↦ (hg t k).trans_lt (by norm_num))⟩,
      hn t⟩, (g.continuous.subtype_mk _).subtype_mk _⟩
  let rad : C(unitInterval × unitInterval, Fin 17 → ℂ) :=
    ⟨fun t k ↦ (R t.1 k : ℂ), by dsimp only [R]; fun_prop⟩
  let radial := fill rad (fun t k ↦ by
    change ‖(R t.1 k : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hR t.1 k)]
    exact hR₁ t.1 k) (fun t k ↦ Complex.ofReal_ne_zero.mpr (hR t.1 k).ne')
  let stem : Path marked_plumbing_basepoint (plumbingMap referenceParameter) :=
    ⟨⟨fun t ↦ radial (t, 0), radial.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      by apply Subtype.ext; apply Subtype.ext; funext k; change (R 0 k : ℂ) = 1; simp [R],
      by apply Subtype.ext; apply Subtype.ext; funext k; change (R 1 k : ℂ) = q k; simp [R, hq]⟩
  refine ⟨stem, ?_, ?_⟩
  · intro t k
    change (R t k : ℂ) = 1 - (t : ℝ) + (t : ℝ) * q k
    rw [hq k]
    dsimp only [R]
    push_cast
    ring
  intro j
  dsimp only
  let z₀ : Fin 17 → ℍ := fun _ ↦ markedRootPlumbingReference
  let chart := markedPhiReferenceTorusPowerMap z₀ markedRootPlumbingExponent false
  let h := horizontalReferenceMeridian j
  have hnorm (t : unitInterval) (k : Fin 17) : ‖(h t).val k‖ = ‖referenceParameter.val k‖ := by
    change ‖(boundary_cover 17 (meridianHorizontal z₀ j t)).val k‖ =
      ‖(boundary_cover 17 z₀).val k‖
    rw [meridianHorizontal_cover, norm_mul]
    by_cases hk : k = j
    · rw [if_pos hk, meridianPhase, Complex.norm_exp_ofReal_mul_I, mul_one]
    · rw [if_neg hk, norm_one, mul_one]
  let n : Path marked_plumbing_basepoint marked_plumbing_basepoint :=
    (h.map chart.val.continuous).cast chart.property.1.symm chart.property.1.symm
  have hn (t : unitInterval) (k : Fin 17) : ‖(n t).val.val k‖ = 1 := by
    change ‖(chart.val (h t)).val.val k‖ = 1
    rw [chart.property.2 _ (hnorm t), if_neg Bool.false_ne_true, norm_pow,
      norm_div, hnorm, div_self (ne_of_gt (referenceParameter.property k).1)]
    exact one_pow _
  have hactual (t : unitInterval) (k : Fin 17) :
      (plumbingMap (h t)).val.val k = q k * (n t).val.val k := by
    change ((markedRootPlumbingRadius : ℂ) * (h t).val k) ^ _ =
      ((markedRootPlumbingRadius : ℂ) * referenceParameter.val k) ^ _ *
        (chart.val (h t)).val.val k
    rw [chart.property.2 _ (hnorm t), if_neg Bool.false_ne_true, ← mul_pow]
    congr 1
    have hk : referenceParameter.val k ≠ 0 := norm_pos_iff.mp (referenceParameter.property k).1
    change _ * _ = (_ * referenceParameter.val k) * ((h t).val k / referenceParameter.val k)
    rw [mul_assoc, mul_comm (referenceParameter.val k), div_mul_cancel₀ _ hk]
  let g : C(unitInterval × unitInterval, Fin 17 → ℂ) :=
    ⟨fun t k ↦ rad t k * (n t.2).val.val k, by
      apply continuous_pi
      intro k
      exact ((continuous_apply k).comp rad.continuous).mul
        (((continuous_apply k).comp (continuous_subtype_val.comp continuous_subtype_val)).comp
          (n.continuous.comp continuous_snd))⟩
  let square := fill g (fun t k ↦ by
    change ‖(R t.1 k : ℂ) * (n t.2).val.val k‖ ≤ 1
    rw [norm_mul, hn, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hR t.1 k)]
    exact hR₁ t.1 k) (fun t k ↦ mul_ne_zero (Complex.ofReal_ne_zero.mpr (hR t.1 k).ne')
      ((n t.2).property k))
  let p := h.map plumbingMap.continuous
  have hs (t : unitInterval) (u : unitInterval) (hu : n u = marked_plumbing_basepoint) :
      stem t = square (t, u) := by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    change (R t k : ℂ) = (R t k : ℂ) * (n u).val.val k
    rw [hu, show marked_plumbing_basepoint.val.val k = 1 from rfl, mul_one]
  have hp (t : unitInterval) : p t = square (1, t) := by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    change (plumbingMap (h t)).val.val k = (R 1 k : ℂ) * (n t).val.val k
    rw [hactual, hq]
    simp [R]
  have hn₀ (t : unitInterval) : n t = square (0, t) := by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    change (n t).val.val k = (R 0 k : ℂ) * (n t).val.val k
    simp [R]
  have he := square_edges square _ _
    (stem.source.symm.trans (hs 0 0 n.source)) (stem.source.symm.trans (hs 0 1 n.target))
    (stem.target.symm.trans (hs 1 0 n.source)) (stem.target.symm.trans (hs 1 1 n.target))
    stem p n (fun t ↦ hs t 0 n.source) (fun t ↦ hs t 1 n.target) hp hn₀
  have hem := congrArg (fun v ↦ Path.Homotopic.Quotient.map v marked_plumbing_configuration) he
  simp only [← Path.Homotopic.Quotient.mk_map, Path.map_trans, ← Path.map_symm, p,
    Path.map_map] at hem
  let conf := marked_plumbing_configuration.comp plumbingMap
  have hh : Path.Homotopic.Quotient.mk ((loopAt j).map conf.continuous) =
      Path.Homotopic.Quotient.mk (h.map conf.continuous) :=
    Quotient.sound ((loop_horizontal j).map conf)
  change Path.Homotopic.Quotient.mk
    ((((stem.map marked_plumbing_configuration.continuous).trans
      ((loopAt j).map conf.continuous))).trans
      (stem.map marked_plumbing_configuration.continuous).symm) = _
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, hh]
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
  rw [hem]
  have hbraid := marked_phi_reference_torus_braid_meridian z₀ markedRootPlumbingExponent false j
  rw [show (if false then (markedPhiPositiveBraid j)⁻¹ else markedPhiPositiveBraid j) =
    markedPhiPositiveBraid j from rfl] at hbraid
  rw [← hbraid]
  unfold markedPhiReferenceTorusBraid markedPhiBoundaryBraid marked_plumbing_braid
  rw [MonoidHom.comp_apply, FundamentalGroup.mapOfEq_apply,
    show Path.Homotopic.Quotient.mk (loopAt j) = Path.Homotopic.Quotient.mk h from
      Quotient.sound (loop_horizontal j)]
  rfl

set_option maxHeartbeats 400000 in
theorem c42_actual_powered_meridian_braid_aux :
    (∀ b, (centreCover b).branch = (marked_plumbing_configuration (plumbingMap b)).val) ∧
    ∃ stem : Path marked_plumbing_basepoint (plumbingMap referenceParameter),
      (∀ t k, (stem t).val.val k =
        (1 - (t : ℝ) : ℂ) + (t : ℝ) * (plumbingMap referenceParameter).val.val k) ∧
      ∀ j : Fin 17,
        let p := (loopAt j).map (marked_plumbing_configuration.comp plumbingMap).continuous
        let s := stem.map marked_plumbing_configuration.continuous
        Path.Homotopic.Quotient.mk ((s.trans p).trans s.symm) =
          FundamentalGroup.toPath ((markedPhiPositiveBraid j) ^ markedRootPlumbingExponent j) := by
  exact ⟨fun b ↦ (MarkedFullBaseGlobalSheet.centre_branch b).trans rfl, radial_stem_braid⟩

set_option maxHeartbeats 400000 in
theorem c42_actual_powered_sweep_path_aux
    (j : Fin 17) :
    ∃ p : Path referenceParameter referenceParameter,
      Path.Homotopic p (loopAt j) ∧
      (∀ t z, ((referenceSweep j).val.1 (t, z)).val.1 = p t) ∧
      (∀ t, (referenceSweep j).val.1 (t, centreInfinity referenceParameter) =
        infinitySection (p t)) := by
  exact ⟨horizontalReferenceMeridian j, (loop_horizontal j).symm, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

set_option maxHeartbeats 400000 in
theorem c42_pointed_compact_meridian_lift_aux
    (j : Fin 17)
    (x : (centreCover referenceParameter).C)
    (hx : (centreCover referenceParameter).map x = OnePoint.infty) :
    let F := printedCommonWindowFamily MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
      printed_fibre_monodromy_agreement_actual
    let z := (F.fibre referenceParameter x).val
    ∃ lift : Path z z, ∀ t,
      F.projection (lift t) = (loopAt j) t ∧ F.sphere (lift t) = OnePoint.infty := by
  intro F z
  let hc := MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
  have hcoords : MarkedCompactTotal.baseMap z = (referenceParameter, OnePoint.infty) :=
    Prod.ext (F.fibre referenceParameter x).property ((F.sphere_fibre referenceParameter x).trans hx)
  have hz : (MarkedCompactTotal.baseMap z).2 ∈
      (centreCover (MarkedCompactTotal.baseMap z).1).puncturedBase := by
    rw [hcoords]
    exact (centreInfinity referenceParameter).property
  obtain ⟨y, hy⟩ := MarkedCompactTotal.exists_global_attachment z hz
  have hybase : MarkedFullBaseGlobalSheet.projection y = referenceConfiguration :=
    Subtype.ext ((congrArg MarkedCompactTotal.baseMap hy).trans hcoords)
  obtain ⟨⟨b, a⟩, rfl⟩ := Quot.exists_rep y
  change b = referenceConfiguration at hybase
  subst b
  let P : Path referenceConfiguration referenceConfiguration := (loopAt j).map infinitySection.continuous
  let e : MarkedFullBaseGlobalSheet.projection ⁻¹' {referenceConfiguration} :=
    ⟨PathSubgroupCover.sheet sheetSubgroup a, rfl⟩
  have hkill : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk P) ∈ sheetSubgroup := by
    rw [MarkedFullBaseGlobalSheet.sheetSubgroup_eq_normalClosure]
    exact Subgroup.subset_normalClosure (Or.inr
      ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (loopAt j)), rfl⟩)
  have hclosed : (hc.monodromy (Path.Homotopic.Quotient.mk P) e).val = e.val := by
    calc
      _ = PathSubgroupCover.sheet sheetSubgroup (a.trans (Path.Homotopic.Quotient.mk P)) :=
        PathSubgroupCover.monodromy_sheet sheetSubgroup hc a (Path.Homotopic.Quotient.mk P)
      _ = e.val := by
        symm
        apply (PathSubgroupCover.sheet_eq_iff sheetSubgroup a _).mpr
        have hnormal : sheetSubgroup.Normal := by
          rw [MarkedFullBaseGlobalSheet.sheetSubgroup_eq_normalClosure]
          infer_instance
        change (FundamentalGroup.fromPath a)⁻¹ *
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk P) *
          FundamentalGroup.fromPath a) ∈ sheetSubgroup
        rw [← mul_assoc]
        simpa only [inv_inv] using
          (hnormal.conj_mem _ hkill (FundamentalGroup.fromPath a)⁻¹)
  let hp₀ : P 0 = MarkedFullBaseGlobalSheet.projection e := P.source
  let L := hc.liftPath P e hp₀
  have h₀ : L 0 = e := hc.liftPath_zero P e hp₀
  have h₁ : L 1 = e := hclosed
  let att : C(MarkedFullBaseGlobalSheet.Total, MarkedCompactTotal.Total) :=
    ⟨fun y ↦ MarkedCompactTotal.attach (.inl y),
      MarkedCompactTotal.globalAttachment_openEmbedding.continuous⟩
  refine ⟨⟨att.comp L, (congrArg att h₀).trans hy, (congrArg att h₁).trans hy⟩, ?_⟩
  intro t
  have ht : MarkedFullBaseGlobalSheet.projection (L t) = P t :=
    congrFun (hc.liftPath_lifts P e hp₀) t
  exact ⟨congrArg (fun v : MarkedFullBaseDescent.Configuration ↦ v.val.1) ht,
    congrArg (fun v : MarkedFullBaseDescent.Configuration ↦ v.val.2) ht⟩

#print axioms c42_actual_powered_meridian_braid_aux
#print axioms c42_actual_powered_sweep_path_aux
#print axioms c42_pointed_compact_meridian_lift_aux

end MarkedActualPoweredMeridianProofs

end HodgeLean.Foundations.Program.G34Native
