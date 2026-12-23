module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreRegularLift
public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreSeamDefs

import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheet
import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreOrbit
import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibrePatchProofs
import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreSeamProofs
import HodgeLean.Foundations.Program.BraidBridgesThreeIsotopy
import HodgeLean.Foundations.Library.Hurwitz.PathSubgroupCoverProofs
import HodgeLean.Foundations.Program.HurwitzPrymCovDegree
import HodgeLean.Foundations.Program.G34Native.PuncturedGeometricConnected
import HodgeLean.Foundations.Program.G34Native.MarkedCompactTotalHausdorff

public section

noncomputable section

open Set Filter Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

open MarkedFullBaseGlobalSheet (centreCover centreInfinity includeCentre sheetSubgroup centre_branch)

local notation "B" => boundary_punctured 17

private abbrev discOrigin : PowerDisc.Disc := ⟨0, by norm_num⟩

open FundamentalGroup Path.Homotopic.Quotient in
private theorem mem_covering_range_of_fixed {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} (cov : IsCoveringMap p)
    {a : X} (e : p ⁻¹' {a}) (l : FundamentalGroup X a)
    (hl : (cov.monodromy l.toPath e).val = e.val) :
    l ∈ (mapOfEq ⟨p, cov.continuous⟩ e.property).range := by
  obtain ⟨e, he⟩ := e
  change p e = a at he
  subst a
  obtain ⟨r, hr⟩ := mk_surjective l.toPath
  let R := cov.liftPath r e r.source
  have hR : R 1 = e := by
    rw [← hr, cov.coe_monodromy_mk] at hl
    exact hl
  let q : Path e e := ⟨R, cov.liftPath_zero r e r.source, hR⟩
  refine ⟨fromPath (mk q), ?_⟩
  apply CategoryTheory.End.ext
  calc
    (mapOfEq ⟨p, cov.continuous⟩ (rfl : p e = p e) (fromPath (mk q))).toPath =
        ((mk q).map ⟨p, cov.continuous⟩).cast rfl rfl :=
      congrArg FundamentalGroup.toPath (mapOfEq_apply _ (rfl : p e = p e) _)
    _ = l.toPath := ?_
  rw [cast_rfl_rfl, ← hr]
  change mk (q.map cov.continuous) = mk r
  exact congrArg mk (Path.ext (cov.liftPath_lifts r e r.source))

private theorem monodromy_cast_val {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} (cov : IsCoveringMap p)
    {a z a' z' : X} (q : Path.Homotopic.Quotient a z)
    (ha : a' = a) (hz : z' = z) (e : p ⁻¹' {a}) :
    (cov.monodromy (q.cast ha hz) ⟨e.val, e.property.trans ha.symm⟩).val =
      (cov.monodromy q e).val := by
  subst a' z'
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

open FundamentalGroup Path.Homotopic.Quotient in
set_option maxHeartbeats 400000 in
private lemma exists_based_regular_lift_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) :
    let D := centreCover b
    let v := (Classical.choose (h b)).val
    ∃ L : C(D.puncturedSurface, MarkedFullBaseGlobalSheet.Total),
      L v = PathSubgroupCover.sheet sheetSubgroup (infinityPath b) ∧
      MarkedFullBaseGlobalSheet.projection ∘ L = includeCentre b ∘ D.puncturedMap := by
  let D := centreCover b
  let Q := D.puncturedMap_isQuotientCoveringMap
  let cov := Q.isCoveringMap
  let v := Classical.choose (h b)
  let a := infinityPath b
  let f : C(D.puncturedSurface, D.puncturedBase) := ⟨D.puncturedMap, cov.continuous⟩
  let i := includeCentre b
  let s₀ := PathSubgroupCover.sheet sheetSubgroup a
  have hv : f v.val = centreInfinity b := v.property
  have hs : MarkedFullBaseGlobalSheet.projection s₀ = (i.comp f) v.val :=
    (congrArg i hv).symm
  let := D.puncturedSurface_pathConnected v.val
  let : ChartedSpace ℂ (OnePoint ℂ) := b4cov_sphChartedSpace
  let : LocallyPathConnectedSpace D.C := ChartedSpace.locallyPathConnectedSpace ℂ D.C
  have hopen : IsOpen (Set.range D.branch)ᶜ := (Set.finite_range D.branch).isClosed.isOpen_compl
  let : LocallyPathConnectedSpace D.puncturedSurface :=
    (hopen.preimage D.holomorphic_map.continuous).locallyPathConnectedSpace
  obtain ⟨L, ⟨hL₀, hL⟩, _⟩ := hcover.existsUnique_continuousMap_lifts_of_range_le hs (by
    rintro _ ⟨l, rfl⟩
    let k := mapOfEq f hv l
    have hk : k.toPath = (l.toPath.map f).cast hv.symm hv.symm := by
      change (mapOfEq f hv l).toPath = _
      exact congrArg FundamentalGroup.toPath (mapOfEq_apply f hv l)
    have hkill : cov.monodromy k.toPath v = v := by
      apply cov.monodromy_eq_of_map_eq l.toPath
      change l.toPath.map f = k.toPath.cast hv hv
      rw [hk]
      erw [Path.Homotopic.Quotient.cast_cast, cast_rfl_rfl]
    have hlabel : Q.fundamentalGroupToMulOpposite v k = MulOpposite.op 1 := by
      rw [Q.fundamentalGroupToMulOpposite_apply_eq_iff, MulOpposite.unop_op, one_smul, hkill]
    have he := ((Classical.choose_spec (h b) k 1).mpr hlabel).trans
      ((Classical.choose_spec (h b) 1 1).mpr (map_one _)).symm
    have hinj : Function.Injective (fun w : MarkedFullBaseGlobalSheet.Total ↦ attach (.inl w)) :=
      fun _ _ hw ↦ Sum.inl_injective
        (Quotient.exact hw : pointLabel (.inl _) = pointLabel (.inl _))
    let w : MarkedFullBaseGlobalSheet.projection ⁻¹' {i (centreInfinity b)} := ⟨s₀, rfl⟩
    have hfix : (hcover.monodromy (k.toPath.map i) w).val = s₀ := by
      calc
        _ = PathSubgroupCover.sheet sheetSubgroup (a.trans (k.toPath.map i)) :=
          PathSubgroupCover.monodromy_sheet sheetSubgroup hcover a (k.toPath.map i)
        _ = PathSubgroupCover.sheet sheetSubgroup
            (a.trans ((1 : FundamentalGroup _ (centreInfinity b)).toPath.map i)) := hinj he
        _ = s₀ := by
          have hr := PathSubgroupCover.monodromy_sheet sheetSubgroup hcover a
            ((1 : FundamentalGroup _ (centreInfinity b)).toPath.map i)
          have hr₀ : (hcover.monodromy (refl (i (centreInfinity b))) w).val = s₀ :=
            congrArg Subtype.val (congrFun hcover.monodromy_refl w)
          exact hr.symm.trans hr₀
    have hcast : (map (i.comp f) v.val l).toPath =
        (k.toPath.map i).cast hs.symm hs.symm := by
      change l.toPath.map (i.comp f) = _
      rw [hk, map_comp, map_cast]
      erw [Path.Homotopic.Quotient.cast_cast, cast_rfl_rfl]
    apply mem_covering_range_of_fixed hcover ⟨s₀, hs⟩
    rw [hcast]
    exact (monodromy_cast_val hcover _ _ _ ⟨s₀, rfl⟩).trans hfix)
  exact ⟨L, hL₀, hL⟩

namespace MarkedCompactFibreLocalGraphProofs

open Manifold in
/-- A small printed branch chart projects by the scaled square in the centred window.
Source: `centre_branch_affine_square_coordinate`.
Consumer: `printed_centre_matched_chart_aux`. -/
theorem printed_centre_square_open_disc
    (b : B) (j : Fin 20) (x : (centreCover b).C)
    (hx : (centreCover b).map x = (centreCover b).branch j) :
    ∃ (f : C(PowerDisc.Disc, (centreCover b).C)) (d : C(PowerDisc.Disc, PowerDisc.Disc)),
      IsOpenEmbedding f ∧ IsOpenEmbedding d ∧
      f ⟨0, by norm_num⟩ = x ∧ d ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩ ∧
      (∀ z, z.val ≠ 0 → (d z).val ≠ 0) ∧
      ∀ z, (centreCover b).map (f z) =
        ((MarkedFullBaseChart.position b j +
          (MarkedFullBaseGlobalSheet.radius b : ℂ) * (d z).val ^ 2 : ℂ) : OnePoint ℂ) := by
  let φ := extChartAt 𝓘(ℂ, ℂ) x
  let L := b4cov_lineEquiv (Module.finrank_self ℂ)
  let A : ℂ → ℂ := fun t ↦ φ x + L t
  have hA : Continuous A := continuous_const.add L.continuous
  have hA₀ : A 0 = φ x := by simp only [A, map_zero, add_zero]
  have hAt : Tendsto A (𝓝 0) (𝓝 (φ x)) := hA₀ ▸ hA.continuousAt
  have hr := (MarkedFullBaseGlobalSheet.powered_positions_separated b).1
  obtain ⟨e, hes, he₀, he⟩ :=
    MarkedCompactFibreProofs.centre_branch_affine_square_coordinate b j x hx
      (a := (MarkedFullBaseGlobalSheet.radius b : ℂ)) (by exact_mod_cast hr.ne')
  have hchart : ∀ᶠ t in 𝓝 (0 : ℂ), A t ∈ φ.target :=
    hAt (extChartAt_target_mem_nhds x)
  have hsource : ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ e.source := e.open_source.mem_nhds hes
  have hec : ContinuousAt e 0 := e.continuousOn.continuousAt hsource
  have hedisc : ∀ᶠ t in 𝓝 (0 : ℂ), ‖e t‖ < 1 := by
    have ht : Tendsto (⇑e) (𝓝 (0 : ℂ)) (𝓝 (e 0)) := hec
    rw [he₀] at ht
    have hunit : {w : ℂ | ‖w‖ < 1} ∈ 𝓝 (0 : ℂ) := by
      simpa only [Metric.ball, dist_zero_right] using
        (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)
    exact ht hunit
  rcases Metric.mem_nhds_iff.mp (he.and (hchart.and (hsource.and hedisc))) with
    ⟨ε, hε, hball⟩
  let t : PowerDisc.Disc → ℂ := fun z ↦ (ε : ℂ) * z.val
  have ht : Continuous t := continuous_const.mul continuous_subtype_val
  have h0 : t discOrigin = 0 := mul_zero _
  have hsmall (z : PowerDisc.Disc) : t z ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
    exact mul_lt_of_lt_one_right hε z.property
  have hlocal (z : PowerDisc.Disc) := hball (hsmall z)
  let f : C(PowerDisc.Disc, (centreCover b).C) :=
    ⟨fun z ↦ φ.symm (A (t z)), (continuousOn_extChartAt_symm x).comp_continuous
      (hA.comp ht) (fun z ↦ (hlocal z).2.1)⟩
  let d : C(PowerDisc.Disc, PowerDisc.Disc) :=
    ⟨fun z ↦ ⟨e (t z), (hlocal z).2.2.2⟩,
      (e.continuousOn.comp_continuous ht (fun z ↦ (hlocal z).2.2.1)).subtype_mk _⟩
  have hDisc : IsOpen {z : ℂ | ‖z‖ < 1} := isOpen_lt continuous_norm continuous_const
  have htOpen : IsOpenEmbedding t :=
    (Homeomorph.mulLeft₀ (ε : ℂ) (by exact_mod_cast hε.ne')).isOpenEmbedding.comp
      hDisc.isOpenEmbedding_subtypeVal
  have hAOpen : IsOpenEmbedding A :=
    (Homeomorph.addLeft (φ x)).isOpenEmbedding.comp L.toHomeomorph.isOpenEmbedding
  have htarget (z : PowerDisc.Disc) : A (t z) ∈ (chartAt ℂ x).target := by
    have hmem := (hlocal z).2.1
    rw [show φ.target = (chartAt ℂ x).target by
      simp only [φ, extChartAt_target, modelWithCornersSelf_coe_symm, preimage_id,
        ModelWithCorners.range_eq_univ, inter_univ]] at hmem
    exact hmem
  have hfOpen : IsOpenEmbedding f := by
    rw [show (f : PowerDisc.Disc → (centreCover b).C) =
        fun z ↦ (chartAt ℂ x).symm (⟨A (t z), htarget z⟩ : (chartAt ℂ x).target) by
      funext z
      simp only [f, ContinuousMap.coe_mk, φ, extChartAt_coe_symm,
        modelWithCornersSelf_coe_symm, Function.comp_id]]
    exact (chartAt ℂ x).symm.isOpenEmbedding_restrict.comp
      ((IsOpenEmbedding.of_comp_iff _ (chartAt ℂ x).open_target.isOpenEmbedding_subtypeVal).mp
        (hAOpen.comp htOpen))
  have hdOpen : IsOpenEmbedding d := by
    let tSource (z : PowerDisc.Disc) : e.source := ⟨t z, (hlocal z).2.2.1⟩
    have htSource : IsOpenEmbedding tSource :=
      (IsOpenEmbedding.of_comp_iff tSource e.open_source.isOpenEmbedding_subtypeVal).mp htOpen
    exact (IsOpenEmbedding.of_comp_iff (⇑d) hDisc.isOpenEmbedding_subtypeVal).mp
      (e.isOpenEmbedding_restrict.comp htSource)
  refine ⟨f, d, hfOpen, hdOpen, ?_, ?_, ?_, fun z ↦ (hlocal z).1⟩
  · change φ.symm (A (t discOrigin)) = x
    rw [h0, hA₀]
    exact φ.left_inv (mem_extChartAt_source x)
  · exact Subtype.ext (show e (t discOrigin) = 0 by rw [h0, he₀])
  · intro z hz hdz
    change e (t z) = 0 at hdz
    have htz : t z = 0 := e.injOn (hlocal z).2.2.1 hes (hdz.trans he₀.symm)
    exact (mul_ne_zero (by exact_mod_cast hε.ne') hz) htz

#print axioms printed_centre_square_open_disc

/-- A small printed branch chart projects by the scaled square in the centred window.
Source: `centre_branch_affine_square_coordinate`.
Consumer: `printed_centre_graph_sequence_aux`. -/
theorem printed_centre_square_disc_aux
    (b : B) (j : Fin 20) (x : (centreCover b).C)
    (hx : (centreCover b).map x = (centreCover b).branch j) :
    ∃ (f : C(PowerDisc.Disc, (centreCover b).C)) (d : C(PowerDisc.Disc, PowerDisc.Disc)),
      f ⟨0, by norm_num⟩ = x ∧ d ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩ ∧
      (∀ z, z.val ≠ 0 → (d z).val ≠ 0) ∧
      ∀ z, (centreCover b).map (f z) =
        ((MarkedFullBaseChart.position b j +
          (MarkedFullBaseGlobalSheet.radius b : ℂ) * (d z).val ^ 2 : ℂ) : OnePoint ℂ) := by
  obtain ⟨f, d, _, _, hf₀, hd₀, hd, hf⟩ := printed_centre_square_open_disc b j x hx
  exact ⟨f, d, hf₀, hd₀, hd, hf⟩

#print axioms printed_centre_square_disc_aux

open MarkedCompactFibreSeam MarkedMovingDiscFill MarkedFullBaseCentredChart
  MarkedFullBaseGlobalSheet in
set_option maxHeartbeats 400000 in
/-- Match the regular part of the printed square chart to one filled patch.
Source: the based regular cover comparison and the centred moving-disc sheet comparison.
Consumer: `printed_centre_matched_chart_aux`. -/
theorem printed_square_disc_match_patch_signed
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) (j : Fin 20)
    (f : C(PowerDisc.Disc, (centreCover b).C)) (d : C(PowerDisc.Disc, PowerDisc.Disc))
    (hd₀ : d ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩)
    (hd : ∀ z, z.val ≠ 0 → (d z).val ≠ 0)
    (hf : ∀ z, (centreCover b).map (f z) =
        ((MarkedFullBaseChart.position b j +
          (MarkedFullBaseGlobalSheet.radius b : ℂ) * (d z).val ^ 2 : ℂ) : OnePoint ℂ)) :
    ∃ (a : Patch) (u : pathComponent a.parameter) (hu : u.val.val = b)
      (flip : Bool),
      let g := signedPatchCoordinate flip d
      a.label = j ∧ g ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩ ∧
      ∀ z, z.val ≠ 0 →
        (g z).val ≠ 0 ∧ (f z, attachedFibreDisc a u hu (g z)) ∈ printedFibrePathGraph h b := by
  obtain ⟨L, hL₀, hL⟩ := exists_based_regular_lift_aux hcover h b
  let p := canonicalPatchParameter b
  let v : pathComponent p := ⟨p, Joined.refl p⟩
  have chart_at_centre (t : PowerDisc.Punctured) :
      (movingDiscChart b (powered_positions_separated b).1
        (powered_positions_separated b).2 p j (v, t)).val =
        (b, ((MarkedFullBaseChart.position b j + (radius b : ℂ) * t.val : ℂ) : OnePoint ℂ)) := by
    change (b, OnePoint.some (b65x_round _ _ _ _)) = _
    have hzero : (fun k ↦ MarkedFullBaseChart.position p.val k -
        MarkedFullBaseChart.position b k) = (0 : Fin 20 → ℂ) := by
      funext k
      exact sub_self _
    rw [b65x_round, hzero, b65x_pushList_zero]
  let square (z : PowerDisc.Punctured) : PowerDisc.Punctured :=
    ⟨(d (fillCoordinate z)).val ^ 2, pow_ne_zero _ (hd _ z.property.1), by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (d (fillCoordinate z)).property (by decide)⟩
  have hr (z : PowerDisc.Punctured) : f (fillCoordinate z) ∈ (centreCover b).puncturedSurface := by
    have hreg := (movingDiscChart b (powered_positions_separated b).1
      (powered_positions_separated b).2 p j (v, square z)).property
    rw [chart_at_centre] at hreg
    change (centreCover b).map (f (fillCoordinate z)) ∉ Set.range (centreCover b).branch
    rw [hf, centre_branch]
    exact hreg
  let z₀ : PowerDisc.Punctured :=
    ⟨((1 / 2 : ℝ) : ℂ), by exact_mod_cast (by norm_num : (1 / 2 : ℝ) ≠ 0),
      by rw [Complex.norm_real]; norm_num⟩
  let w := L ⟨f (fillCoordinate z₀), hr z₀⟩
  have hw : MarkedFullBaseGlobalSheet.projection w =
      movingDiscChart b (powered_positions_separated b).1
        (powered_positions_separated b).2 p j (v, square z₀) := by
    apply Subtype.ext
    rw [chart_at_centre]
    have he := congrFun hL (⟨f (fillCoordinate z₀), hr z₀⟩ : (centreCover b).puncturedSurface)
    change MarkedFullBaseGlobalSheet.projection w =
      includeCentre b ((centreCover b).puncturedMap ⟨f (fillCoordinate z₀), hr z₀⟩) at he
    rw [he]
    exact Prod.ext rfl (hf (fillCoordinate z₀))
  obtain ⟨a, ha, hap, hj, hu₀, hsquare, hseam⟩ :=
    patch_through_marked_sheet_aux hcover h b j (square z₀) w hw
  let u := (discModelPoint a.sheet).1
  have hu : u.val.val = b := (congrArg Subtype.val hu₀).trans hap
  let r := (discModelPoint a.sheet).2
  let q := (d (fillCoordinate z₀)).val
  have hroot : r.val = q ∨ r.val = -q := by
    have hprod : (r.val - q) * (r.val + q) = 0 := by
      calc
        _ = r.val ^ 2 - q ^ 2 := by ring
        _ = 0 := sub_eq_zero.mpr hsquare
    exact (mul_eq_zero.mp hprod).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  have hsign : ∃ flip : Bool, (signedPatchCoordinate flip d (fillCoordinate z₀)).val = r.val := by
    rcases hroot with he | he
    · exact ⟨false, he.symm⟩
    · refine ⟨true, ?_⟩
      change (-1 : ℂ) * q = r.val
      rw [neg_one_mul, he]
  obtain ⟨flip, hflip⟩ := hsign
  have hg (z : PowerDisc.Disc) (hz : z.val ≠ 0) : (signedPatchCoordinate flip d z).val ≠ 0 := by
    cases flip
    · exact hd z hz
    · change (-1 : ℂ) * (d z).val ≠ 0
      exact mul_ne_zero (by norm_num) (hd z hz)
  have hmatch : seam a (u, puncturedCoordinate (signedPatchCoordinate flip d) hg z₀) = w := by
    have hpoint : puncturedCoordinate (signedPatchCoordinate flip d) hg z₀ = r :=
      Subtype.ext hflip
    rw [hpoint]
    exact hseam
  obtain ⟨hg₀, hgraph⟩ :=
    printed_signed_seam_graph_aux hcover h b j f d hd₀ hf hr L hL₀ hL
      a ha u hu₀ hu hj flip hg z₀ hmatch
  exact ⟨a, u, hu, flip, hj, hg₀, hgraph⟩

#print axioms printed_square_disc_match_patch_signed

open MarkedCompactFibreSeam MarkedMovingDiscFill MarkedFullBaseCentredChart
  MarkedFullBaseGlobalSheet in
set_option maxHeartbeats 400000 in
/-- Match the regular part of the printed square chart to one filled patch.
Source: the based regular cover comparison and the centred moving-disc sheet comparison.
Consumer: `printed_centre_graph_sequence_aux`. -/
theorem printed_square_disc_match_patch_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) (j : Fin 20)
    (f : C(PowerDisc.Disc, (centreCover b).C)) (d : C(PowerDisc.Disc, PowerDisc.Disc))
    (hd₀ : d ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩)
    (hd : ∀ z, z.val ≠ 0 → (d z).val ≠ 0)
    (hf : ∀ z, (centreCover b).map (f z) =
        ((MarkedFullBaseChart.position b j +
          (MarkedFullBaseGlobalSheet.radius b : ℂ) * (d z).val ^ 2 : ℂ) : OnePoint ℂ)) :
    ∃ (a : Patch) (u : pathComponent a.parameter) (hu : u.val.val = b)
      (g : C(PowerDisc.Disc, PowerDisc.Disc)),
      a.label = j ∧ g ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩ ∧
      ∀ z, z.val ≠ 0 →
        (g z).val ≠ 0 ∧ (f z, attachedFibreDisc a u hu (g z)) ∈ printedFibrePathGraph h b := by
  obtain ⟨a, u, hu, flip, hj, hg₀, hgraph⟩ :=
    printed_square_disc_match_patch_signed hcover h b j f d hd₀ hd hf
  exact ⟨a, u, hu, signedPatchCoordinate flip d, hj, hg₀, hgraph⟩

#print axioms printed_square_disc_match_patch_aux

end MarkedCompactFibreLocalGraphProofs

private theorem disc_nonzero_sequence :
    ∃ z : ℕ → PowerDisc.Disc,
      Filter.Tendsto z Filter.atTop (𝓝 discOrigin) ∧ ∀ n, (z n).val ≠ 0 := by
  have hopen : IsOpen {z : ℂ | ‖z‖ < 1} := isOpen_lt continuous_norm continuous_const
  have hdense : Dense (Subtype.val ⁻¹' ({(0 : ℂ)}ᶜ) : Set PowerDisc.Disc) :=
    (dense_compl_singleton (0 : ℂ)).preimage hopen.isOpenEmbedding_subtypeVal.isOpenMap
  obtain ⟨z, hz, ht⟩ := mem_closure_iff_seq_limit.mp (hdense discOrigin)
  exact ⟨z, ht, hz⟩

/-- A matched vertical chart supplies regular endpoint pairs approaching the printed centre.
Source: the local square coordinates and the based endpoint comparison.
Consumer: `printed_centre_mem_local_graph_closure_aux`. -/
theorem printed_centre_graph_sequence_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) (j : Fin 20)
    (x : (centreCover b).C) (hx : (centreCover b).map x = (centreCover b).branch j) :
    ∃ (a : Patch) (u : pathComponent a.parameter) (hu : u.val.val = b),
      a.label = j ∧ ∃ q : ℕ → (centreCover b).C × PowerDisc.Disc,
        Filter.Tendsto q Filter.atTop (𝓝 (x, (⟨0, by norm_num⟩ : PowerDisc.Disc))) ∧
        ∀ n, (q n).2.val ≠ 0 ∧ ((q n).1, attachedFibreDisc a u hu (q n).2) ∈
          printedFibrePathGraph h b := by
  obtain ⟨f, d, hf₀, hd₀, hd, hf⟩ :=
    MarkedCompactFibreLocalGraphProofs.printed_centre_square_disc_aux b j x hx
  obtain ⟨a, u, hu, g, hj, hg₀, hgraph⟩ :=
    MarkedCompactFibreLocalGraphProofs.printed_square_disc_match_patch_aux hcover h b j f d hd₀ hd hf
  obtain ⟨z, hz, hne⟩ := disc_nonzero_sequence
  refine ⟨a, u, hu, hj, fun n ↦ (f (z n), g (z n)), ?_, fun n ↦ hgraph (z n) (hne n)⟩
  have hft : Filter.Tendsto f (𝓝 discOrigin) (𝓝 x) := by
    rw [← hf₀]
    exact f.continuous.continuousAt
  have hgt : Filter.Tendsto g (𝓝 discOrigin) (𝓝 discOrigin) := by
    have ht : Filter.Tendsto g (𝓝 discOrigin) (𝓝 (g discOrigin)) :=
      g.continuous.continuousAt
    rwa [hg₀] at ht
  exact (hft.comp hz).prodMk_nhds (hgt.comp hz)

#print axioms printed_centre_graph_sequence_aux

private theorem printed_centre_closure_of_graph_sequence
    (h : PrintedFibreMonodromyAgreement) (b : B) (x : (centreCover b).C)
    (a : Patch) (u : pathComponent a.parameter) (hu : u.val.val = b)
    (q : ℕ → (centreCover b).C × PowerDisc.Disc)
    (hq : Filter.Tendsto q Filter.atTop (𝓝 (x, (⟨0, by norm_num⟩ : PowerDisc.Disc))))
    (hgraph : ∀ n, (q n).2.val ≠ 0 ∧
      ((q n).1, attachedFibreDisc a u hu (q n).2) ∈ printedFibrePathGraph h b) :
    (x, (⟨0, by norm_num⟩ : PowerDisc.Disc)) ∈
      closure {p : (centreCover b).C × PowerDisc.Disc |
        p.2.val ≠ 0 ∧ (p.1, attachedFibreDisc a u hu p.2) ∈ printedFibrePathGraph h b} :=
  mem_closure_of_tendsto hq (Filter.Eventually.of_forall hgraph)

theorem printed_centre_mem_local_graph_closure_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) (j : Fin 20)
    (x : (centreCover b).C) (hx : (centreCover b).map x = (centreCover b).branch j) :
    ∃ (a : Patch) (u : pathComponent a.parameter) (hu : u.val.val = b),
      a.label = j ∧
      (x, (⟨0, by norm_num⟩ : PowerDisc.Disc)) ∈
        closure {p : (centreCover b).C × PowerDisc.Disc |
          p.2.val ≠ 0 ∧ (p.1, attachedFibreDisc a u hu p.2) ∈ printedFibrePathGraph h b} := by
  obtain ⟨a, u, hu, hj, q, hq, hgraph⟩ := printed_centre_graph_sequence_aux hcover h b j x hx
  exact ⟨a, u, hu, hj, printed_centre_closure_of_graph_sequence h b x a u hu q hq hgraph⟩

#print axioms printed_centre_closure_of_graph_sequence
#print axioms printed_centre_mem_local_graph_closure_aux

private theorem exists_lift_endpoint {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {f : E → X} (cov : IsCoveringMap f) {a : X} (v : f ⁻¹' {a}) (u : E)
    [PathConnectedSpace E] :
    ∃ p : Path.Homotopic.Quotient a (f u), (cov.monodromy p v).val = u := by
  obtain ⟨v, hv⟩ := v
  change f v = a at hv
  subst a
  let r := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath v u)
  exact ⟨r.map ⟨f, cov.continuous⟩, congrArg Subtype.val (cov.monodromy_map r)⟩

open Path.Homotopic.Quotient in
set_option maxHeartbeats 400000 in
theorem punctured_fibre_path_graph_unique_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) :
    (∀ x : (centreCover b).C, (centreCover b).map x ∉ Set.range (centreCover b).branch →
      ∃! y : CompactFibre b, (x, y) ∈ printedFibrePathGraph h b) ∧
    (∀ y : CompactFibre b, (baseMap y.val).2 ∉ Set.range (centreCover b).branch →
      ∃! x : (centreCover b).C, (x, y) ∈ printedFibrePathGraph h b) := by
  let D := centreCover b
  let Q := D.puncturedMap_isQuotientCoveringMap
  let C := Q.isCoveringMap
  let x₀ := Classical.choose (h b)
  let a := infinityPath b
  let X {s : D.puncturedBase} (p : Path.Homotopic.Quotient (centreInfinity b) s) :=
    (C.monodromy p x₀).val.val
  let Y {s : D.puncturedBase} (p : Path.Homotopic.Quotient (centreInfinity b) s) :
      CompactFibre b :=
    ⟨attach (.inl (PathSubgroupCover.sheet sheetSubgroup (a.trans (p.map (includeCentre b))))), rfl⟩
  have hX {s : D.puncturedBase} (p : Path.Homotopic.Quotient (centreInfinity b) s) :
      D.map (X p) = s.val :=
    congrArg Subtype.val (show D.puncturedMap (C.monodromy p x₀).val = s from
      (C.monodromy p x₀).property)
  have hY {s : D.puncturedBase} (p : Path.Homotopic.Quotient (centreInfinity b) s) :
      (baseMap (Y p).val).2 = s.val := rfl
  have hpair {s : D.puncturedBase} (p : Path.Homotopic.Quotient (centreInfinity b) s) :
      (X p, Y p) ∈ printedFibrePathGraph h b := ⟨s, p, rfl, rfl⟩
  have hcompare {s : D.puncturedBase} (p q : Path.Homotopic.Quotient (centreInfinity b) s) :
      X p = X q ↔ Y p = Y q :=
    MarkedCompactFibreProofs.printed_fibre_path_endpoints_eq_iff hcover h b p q
  constructor
  · intro x hx
    let s : D.puncturedBase := ⟨D.map x, hx⟩
    let u : D.puncturedSurface := ⟨x, hx⟩
    let := D.puncturedSurface_pathConnected x₀.val
    obtain ⟨p, hp⟩ := exists_lift_endpoint C x₀ u
    have hp : X (s := s) p = x := congrArg Subtype.val hp
    refine ⟨Y p, hp ▸ hpair p, ?_⟩
    intro y hy
    obtain ⟨t, q, hq, hy⟩ := hy
    have hts : t = s := Subtype.ext ((hX q).symm.trans (congrArg D.map hq.symm))
    subst t
    exact (Subtype.ext hy).trans ((hcompare q p).mp (hq.symm.trans hp.symm))
  · intro y hy
    obtain ⟨w, hw⟩ : ∃ w : MarkedFullBaseGlobalSheet.Total, y.val = attach (.inl w) := by
      obtain ⟨z, hz⟩ := Quotient.mk_surjective y.val
      cases z with
      | inl w => exact ⟨w, hz.symm⟩
      | inr z =>
        obtain ⟨d, u, t⟩ := z
        by_cases ht : t.val = 0
        · exfalso
          apply hy
          let P := MarkedCompactTotalProofs.baseMap_patchMap d (u, t)
          have hparam : u.val.val = b := (congrArg Prod.fst P).symm.trans
            ((congrArg (fun v ↦ (baseMap v).1) hz).trans y.property)
          have htrack := b65x_round_centre (MarkedFullBaseChart.position d.centre)
            (fun j ↦ MarkedFullBaseChart.position u.val.val j -
              MarkedFullBaseChart.position d.centre j)
            (MarkedFullBaseGlobalSheet.powered_positions_separated d.centre).1 u.val.property
            (MarkedFullBaseGlobalSheet.powered_positions_separated d.centre).2 d.label
          rw [add_sub_cancel] at htrack
          have hproj := congrArg Prod.snd P
          dsimp only at hproj
          rw [ht, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] at hproj
          refine ⟨d.label, ?_⟩
          rw [← hz, centre_branch, ← hparam]
          change (MarkedFullBaseChart.position u.val.val d.label : OnePoint ℂ) =
            (baseMap (patchMap d (u, t))).2
          rw [hproj]
          exact (congrArg OnePoint.some htrack).symm
        · refine ⟨seam d (u, ⟨t.val, ht, t.property⟩), hz.symm.trans ?_⟩
          apply Quotient.sound
          change pointLabel (.inr ⟨d, u, t⟩) = _
          simp only [pointLabel, dite_eq_right ht]
    let s : D.puncturedBase := ⟨(baseMap y.val).2, hy⟩
    have hwproj : MarkedFullBaseGlobalSheet.projection w = includeCentre b s :=
      Subtype.ext (Prod.ext
        ((congrArg (fun v ↦ (baseMap v).1) hw).symm.trans y.property)
        (congrArg (fun v ↦ (baseMap v).2) hw).symm)
    obtain ⟨p, hp⟩ := vertical_orbit_exhaustion_aux hcover b s w hwproj
    have hpY : y = Y p := Subtype.ext (hw.trans (congrArg (fun w ↦ attach (.inl w)) hp.symm))
    refine ⟨X p, hpY.symm ▸ hpair p, ?_⟩
    intro x hx
    obtain ⟨t, q, hx, hq⟩ := hx
    have hts : t = s := Subtype.ext ((hY q).symm.trans
      (congrArg (fun v ↦ (baseMap v).2) hq.symm))
    subst t
    exact hx.trans ((hcompare q p).mpr ((Subtype.ext hq).symm.trans hpY))

open FundamentalGroup Path.Homotopic.Quotient in
set_option maxHeartbeats 400000 in
private theorem exists_continuous_regular_graph
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) :
    ∃ F : C((centreCover b).puncturedSurface, CompactFibre b),
      ∀ x, (x.val, F x) ∈ printedFibrePathGraph h b := by
  let D := centreCover b
  obtain ⟨L, hL₀, hL⟩ := exists_based_regular_lift_aux hcover h b
  let F (u : D.puncturedSurface) : CompactFibre b :=
    ⟨attach (.inl (L u)), congrArg (fun z : MarkedFullBaseDescent.Configuration ↦ z.val.1)
      (congrFun hL u)⟩
  refine ⟨⟨F, Continuous.subtype_mk
    ((continuous_coinduced_rng.comp continuous_inl).comp L.continuous) _⟩, ?_⟩
  intro u
  exact MarkedCompactFibreLocalGraphProofs.based_regular_lift_graph hcover h b L hL₀ hL
    u (F u) rfl

set_option maxHeartbeats 400000 in
theorem punctured_fibre_mem_closure_iff_path_graph_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B)
    (x : (centreCover b).C) (y : CompactFibre b)
    (hregular : ((centreCover b).map x ∉ Set.range (centreCover b).branch) ∨
      ((baseMap y.val).2 ∉ Set.range (centreCover b).branch)) :
    (x, y) ∈ closure (printedFibrePathGraph h b) ↔ (x, y) ∈ printedFibrePathGraph h b := by
  let D := centreCover b
  have hbase : Continuous (fun y : CompactFibre b ↦ (baseMap y.val).2) :=
    continuous_snd.comp (compact_total_continuous_aux.comp continuous_subtype_val)
  let : ChartedSpace ℂ (OnePoint ℂ) := b4cov_sphChartedSpace
  have hmap : Continuous D.map := D.holomorphic_map.continuous
  have hdiag : IsClosed {z : D.C × CompactFibre b | D.map z.1 = (baseMap z.2.val).2} :=
    isClosed_eq (hmap.comp continuous_fst) (hbase.comp continuous_snd)
  have hsub : printedFibrePathGraph h b ⊆
      {z : D.C × CompactFibre b | D.map z.1 = (baseMap z.2.val).2} := by
    rintro ⟨u, v⟩ ⟨s, p, hu, hv⟩
    change D.map u = (baseMap v.val).2
    change u = _ at hu
    change v.val = _ at hv
    have hprinted : D.map u = s.val := (congrArg D.map hu).trans
      (congrArg Subtype.val (D.puncturedMap_isQuotientCoveringMap.isCoveringMap.monodromy p
        (Classical.choose (h b))).property)
    exact hprinted.trans (congrArg (fun z ↦ (baseMap z).2) hv).symm
  refine ⟨fun hc ↦ ?_, fun hg ↦ subset_closure hg⟩
  have he : D.map x = (baseMap y.val).2 := closure_minimal hsub hdiag hc
  have hx : D.map x ∉ Set.range D.branch := hregular.elim id (fun hy hx ↦ hy (he ▸ hx))
  obtain ⟨F, hF⟩ := exists_continuous_regular_graph hcover h b
  let u : D.puncturedSurface := ⟨x, hx⟩
  let j : D.puncturedSurface × CompactFibre b → D.C × CompactFibre b :=
    fun p ↦ (p.1.val, p.2)
  have hopen : IsOpen (Set.range D.branch)ᶜ := (Set.finite_range D.branch).isClosed.isOpen_compl
  have hj : IsOpenEmbedding j :=
    (hopen.preimage hmap).isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  have hc' : (u, y) ∈ closure (j ⁻¹' printedFibrePathGraph h b) := by
    rw [← hj.isOpenMap.preimage_closure_eq_closure_preimage hj.continuous]
    exact hc
  let : T2Space Total := compact_total_t2 hcover
  have hclosed : IsClosed {p : D.puncturedSurface × CompactFibre b | F p.1 = p.2} :=
    isClosed_eq (F.continuous.comp continuous_fst) continuous_snd
  have hsubset : j ⁻¹' printedFibrePathGraph h b ⊆
      {p : D.puncturedSurface × CompactFibre b | F p.1 = p.2} := by
    rintro ⟨w, v⟩ hw
    obtain ⟨z, _, hz⟩ := (punctured_fibre_path_graph_unique_aux hcover h b).1 w.val w.property
    exact (hz _ (hF w)).trans (hz _ hw).symm
  have hy : F u = y := closure_minimal hsubset hclosed hc'
  exact hy ▸ hF u



#print axioms punctured_fibre_path_graph_unique_aux
#print axioms punctured_fibre_mem_closure_iff_path_graph_aux

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
