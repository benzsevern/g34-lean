module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreDefs

import HodgeLean.Foundations.Library.Hurwitz.PathSubgroupCoverProofs
import HodgeLean.Foundations.Program.RadialTransportSquare
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromyExactness

public section

noncomputable section

open scoped unitInterval

open Set Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

open MarkedFullBaseGlobalSheet (centreCover centreInfinity includeCentre sheetSubgroup)
open MarkedFullBaseChart (position)

local notation "B" => boundary_punctured 17

open MarkedFullBaseDescent (Configuration infinitySection)
open MarkedFullBaseGlobalSheet (referenceConfiguration referenceParameter centre_branch)
open MarkedFullBaseReferenceMonodromy (referenceParameterProjection)

set_option maxHeartbeats 400000 in
private theorem factor_configuration_path
    {b : B} {s : (centreCover b).puncturedBase}
    (r : Path referenceConfiguration (includeCentre b s)) :
    ∃ p : Path (centreInfinity b) s,
      r.Homotopic (((r.map referenceParameterProjection.continuous).map
        infinitySection.continuous).trans (p.map (includeCentre b).continuous)) := by
  let q : Path referenceParameter b := r.map referenceParameterProjection.continuous
  let Q : unitInterval × unitInterval → Fin 20 → ℂ := fun u ↦ position (q (max u.1 u.2))
  have hQ : Continuous Q :=
    MarkedFullBaseReferenceMonodromy.position_continuous.comp
      (q.continuous.comp (continuous_fst.max continuous_snd))
  have hinj (u : unitInterval × unitInterval) : Function.Injective (Q u) :=
    fun _ _ he ↦ MarkedFullBaseGlobalSheet.position_injective _ (congrArg OnePoint.some he)
  obtain ⟨F, hbij, hzero, hbranch, hinfty⟩ := rtc_square_sphere Q hQ hinj
  -- Move each point of the path along the parameter track up to the cut time.
  let z : unitInterval × unitInterval → OnePoint ℂ :=
    fun u ↦ F ((u.2, u.1), (r u.2).val.2)
  have hz : Continuous z := F.continuous.comp
    ((continuous_snd.prodMk continuous_fst).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp (r.continuous.comp continuous_snd))))
  have havoid (t u : unitInterval) :
      z (t, u) ∉ Set.range (fun j : Fin 20 ↦ (position (q (max u t)) j : OnePoint ℂ)) := by
    rintro ⟨j, hj⟩
    have he := (hbij u t).1 ((hbranch u t j).trans hj)
    change (position (q (max u 0)) j : OnePoint ℂ) = (r u).val.2 at he
    rw [max_eq_left (unitInterval.nonneg' (t := u))] at he
    exact (r u).property ⟨j, he⟩
  let lift : unitInterval × unitInterval → Configuration :=
    fun u ↦ ⟨(q (max u.2 u.1), z u), havoid u.1 u.2⟩
  have hlift : Continuous lift :=
    ((q.continuous.comp (continuous_snd.max continuous_fst)).prodMk hz).subtype_mk _
  have hsource (t : unitInterval) : lift (t, 0) = infinitySection (q t) := by
    apply Subtype.ext
    refine Prod.ext (congrArg q (max_eq_right (unitInterval.nonneg' (t := t)))) ?_
    change F ((0, t), (r 0).val.2) = OnePoint.infty
    rw [r.source]
    exact hinfty 0 t
  have hzeroLift (u : unitInterval) : lift (0, u) = r u := by
    apply Subtype.ext
    refine Prod.ext ?_ (hzero u (r u).val.2)
    exact congrArg q (max_eq_left (unitInterval.nonneg' (t := u)))
  let front (t : unitInterval) : Path referenceConfiguration (infinitySection (q t)) :=
    { toFun := fun u ↦ infinitySection (q (min t u))
      continuous_toFun := infinitySection.continuous.comp
        (q.continuous.comp (continuous_const.min continuous_id))
      source' := by
        change infinitySection (q (min t 0)) = referenceConfiguration
        rw [min_eq_right (unitInterval.nonneg' (t := t)), q.source]
      target' := by
        change infinitySection (q (min t 1)) = infinitySection (q t)
        rw [min_eq_left (unitInterval.le_one' (t := t))] }
  let middle (t : unitInterval) : Path (infinitySection (q t)) (lift (t, 1)) :=
    { toFun := fun u ↦ lift (t, u)
      continuous_toFun := hlift.comp (continuous_const.prodMk continuous_id)
      source' := hsource t
      target' := rfl }
  -- The endpoint may move within the final fibre. Follow its track back to the endpoint.
  let back (t : unitInterval) : Path (lift (t, 1)) (includeCentre b s) :=
    { toFun := fun u ↦ lift (min t (σ u), 1)
      continuous_toFun := hlift.comp
        ((continuous_const.min unitInterval.continuous_symm).prodMk continuous_const)
      source' := by
        change lift (min t (σ 0), 1) = lift (t, 1)
        rw [unitInterval.symm_zero, min_eq_left (unitInterval.le_one' (t := t))]
      target' := by
        change lift (min t (σ 1), 1) = includeCentre b s
        rw [unitInterval.symm_one, min_eq_right (unitInterval.nonneg' (t := t)),
          hzeroLift, r.target] }
  let paths (t : unitInterval) := (front t).trans ((middle t).trans (back t))
  have hp : Continuous (fun u : unitInterval × unitInterval ↦ paths u.1 u.2) :=
    Path.trans_continuous_family front
      (infinitySection.continuous.comp (q.continuous.comp (continuous_fst.min continuous_snd)))
      (fun t ↦ (middle t).trans (back t))
      (Path.trans_continuous_family middle hlift back
        (hlift.comp ((continuous_fst.min (unitInterval.continuous_symm.comp continuous_snd)).prodMk
          continuous_const)))
  have hfront0 : (front 0).cast rfl (congrArg infinitySection q.source).symm =
      Path.refl referenceConfiguration := by
    apply Path.ext
    funext u
    change infinitySection (q (min 0 u)) = referenceConfiguration
    rw [min_eq_left (unitInterval.nonneg' (t := u)), q.source]
  have hfront1 : (front 1).cast rfl (congrArg infinitySection q.target).symm =
      q.map infinitySection.continuous := by
    apply Path.ext
    funext u
    change infinitySection (q (min 1 u)) = infinitySection (q u)
    rw [min_eq_right (unitInterval.le_one' (t := u))]
  have hmid0 : (middle 0).cast (congrArg infinitySection q.source).symm
      ((hzeroLift 1).trans r.target).symm = r := Path.ext (funext hzeroLift)
  have hback0 : (back 0).cast ((hzeroLift 1).trans r.target).symm rfl =
      Path.refl (includeCentre b s) := by
    apply Path.ext
    funext u
    change lift (min 0 (σ u), 1) = includeCentre b s
    rw [min_eq_left unitInterval.nonneg']
    exact (hzeroLift 1).trans r.target
  let tail := ((middle 1).trans (back 1)).cast (congrArg infinitySection q.target).symm rfl
  have hparam (u : unitInterval) : (tail u).val.1 = b := by
    change (((middle 1).trans (back 1)) u).val.1 = b
    rw [Path.trans_apply]
    split
    · change q (max _ 1) = b
      rw [max_eq_right unitInterval.le_one', q.target]
    · change q (max 1 _) = b
      rw [max_eq_left unitInterval.le_one', q.target]
  have hmem (u : unitInterval) : (tail u).val.2 ∉ Set.range (centreCover b).branch := by
    rw [centre_branch]
    rintro ⟨j, hj⟩
    exact (tail u).property ⟨j,
      (congrArg (fun c : B ↦ (position c j : OnePoint ℂ)) (hparam u)).trans hj⟩
  let p : Path (centreInfinity b) s :=
    { toFun := fun u ↦ ⟨(tail u).val.2, hmem u⟩
      continuous_toFun :=
        (continuous_snd.comp (continuous_subtype_val.comp tail.continuous)).subtype_mk _
      source' := Subtype.ext (congrArg (fun x : Configuration ↦ x.val.2) tail.source)
      target' := Subtype.ext (congrArg (fun x : Configuration ↦ x.val.2) tail.target) }
  have htail : tail = p.map (includeCentre b).continuous :=
    Path.ext (funext fun u ↦ Subtype.ext (Prod.ext (hparam u) rfl))
  have h1 : paths 1 = (q.map infinitySection.continuous).trans
      (p.map (includeCentre b).continuous) := by
    rw [← htail, ← hfront1] <;> rfl
  have h0 : paths 0 = (Path.refl referenceConfiguration).trans
      (r.trans (Path.refl (includeCentre b s))) := by
    rw [← hfront0, ← hmid0, ← hback0] <;> rfl
  refine ⟨p, ?_⟩
  have H : (paths 0).Homotopy (paths 1) :=
    { toContinuousMap := ⟨_, hp⟩
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl
      prop' := by
        intro t u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact (paths t).source.trans (paths 0).source.symm
        · obtain rfl : u = 1 := Set.mem_singleton_iff.mp hu
          exact (paths t).target.trans (paths 0).target.symm }
  have hunit : (paths 0).Homotopic r := by
    rw [h0]
    exact ⟨(Path.Homotopy.reflTrans _).trans (Path.Homotopy.transRefl _)⟩
  exact hunit.symm.trans ⟨H.cast rfl h1⟩

open Path.Homotopic.Quotient in
theorem vertical_orbit_exhaustion_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (b : B) (s : (centreCover b).puncturedBase)
    (y : MarkedFullBaseGlobalSheet.Total)
    (hy : MarkedFullBaseGlobalSheet.projection y = includeCentre b s) :
    ∃ p : Path.Homotopic.Quotient (centreInfinity b) s,
      PathSubgroupCover.sheet sheetSubgroup ((infinityPath b).trans (p.map (includeCentre b))) = y := by
  induction y using Quot.ind with
  | mk y =>
    obtain ⟨t, r⟩ := y
    change t = includeCentre b s at hy
    subst t
    obtain ⟨r, rfl⟩ := mk_surjective r
    obtain ⟨p, hp⟩ := factor_configuration_path r
    refine ⟨mk p, ?_⟩
    have hr := Path.Homotopic.Quotient.eq.mpr hp
    change mk r = ((mk (r.map referenceParameterProjection.continuous)).map
      infinitySection).trans ((mk p).map (includeCentre b)) at hr
    change PathSubgroupCover.sheet sheetSubgroup _ =
      PathSubgroupCover.sheet sheetSubgroup (mk r)
    rw [hr]
    let a := mk (MarkedFullBaseGlobalSheet.MarkedFullBaseGlobalSheetDefs.centreSelectedPath b)
    let d := mk (r.map referenceParameterProjection.continuous)
    let f := infinitySection
    let k := FundamentalGroup.fromPath (d.trans a.symm)
    have hk : FundamentalGroup.map f referenceParameter k ∈ sheetSubgroup := by
      rw [MarkedFullBaseGlobalSheet.sheetSubgroup_eq_normalClosure]
      exact Subgroup.subset_normalClosure (Or.inr ⟨k, rfl⟩)
    apply Quot.sound
    refine ⟨rfl, FundamentalGroup.map f referenceParameter k, hk, ?_⟩
    rw [cast_rfl_rfl]
    change (d.map f).trans ((mk p).map (includeCentre b)) =
      ((d.trans a.symm).map f).trans ((a.map f).trans ((mk p).map (includeCentre b)))
    let q := r.map referenceParameterProjection.continuous
    let q₀ := MarkedFullBaseGlobalSheet.MarkedFullBaseGlobalSheetDefs.centreSelectedPath b
    have hmap : (d.trans a.symm).map f = (d.map f).trans (a.map f).symm :=
      congrArg mk (Path.map_trans q q₀.symm f.continuous)
    let v := (mk p).map (includeCentre b)
    have hcancel : ((a.map f).symm).trans ((a.map f).trans v) = v :=
      (trans_assoc (a.map f).symm (a.map f) v).symm.trans
        ((congrArg (fun g ↦ g.trans v) (symm_trans (a.map f))).trans (refl_trans v))
    calc
      (d.map f).trans v =
          (d.map f).trans ((a.map f).symm.trans ((a.map f).trans v)) :=
        congrArg ((d.map f).trans) hcancel.symm
      _ = ((d.map f).trans (a.map f).symm).trans ((a.map f).trans v) :=
        (trans_assoc (d.map f) (a.map f).symm ((a.map f).trans v)).symm
      _ = ((d.trans a.symm).map f).trans ((a.map f).trans v) :=
        congrArg (fun g ↦ g.trans ((a.map f).trans v)) hmap.symm

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
