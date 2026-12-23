module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactCommonWindowDefs

import all HodgeLean.Foundations.Program.G34Native.MarkedCompactTotalProofs
import all HodgeLean.Foundations.Program.G34Native.MarkedCompactTotalChecks
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheetProofs
import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreLocalGraph
import all HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreSeamProofs
import all HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreLocalGraphProofs
import all HodgeLean.Foundations.Program.G34Native.MarkedCompactFibrePatchProofs
import HodgeLean.Foundations.Program.G34Native.PuncturedGeometricConnected
import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibre
import all HodgeLean.Foundations.Program.G34Native.MarkedCompactTotalHausdorffProofs
import Mathlib.Topology.Algebra.Module.LocallyConvex

public section

noncomputable section

open Set Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library
open HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

private theorem printedCommonWindow_isOpen (c : boundary_punctured 17) :
    IsOpen (printedCommonWindow c) := by
  let : LocallyPathConnectedSpace (boundary_punctured 17) :=
    (boundary_punctured 17).isOpen.locallyPathConnectedSpace
  have hparam := centredParameters_open c (MarkedFullBaseGlobalSheet.radius c)
  let : LocallyPathConnectedSpace
      (MarkedFullBaseCentredChart.CentredParameters c (MarkedFullBaseGlobalSheet.radius c)) :=
    hparam.locallyPathConnectedSpace
  exact hparam.isOpenMap_subtype_val _ (IsOpen.pathComponent
    (MarkedCompactFibreSeam.canonicalPatchParameter c))

open MarkedFullBaseGlobalSheet (centreCover)

local notation "B" => boundary_punctured 17
local notation "Sheets" => MarkedFullBaseGlobalSheet.Total
set_option quotPrecheck false in
local notation "Good(" h ", " c ", " e ")" =>
  ((fun chart : OpenPartialHomeomorph Total (B × (centreCover c).C) ↦
    chart.source ⊆ (Prod.fst ∘ baseMap) ⁻¹' printedCommonWindow c ∧
    chart.target ⊆ printedCommonWindow c ×ˢ univ ∧
    ∀ x ∈ (Prod.fst ∘ baseMap) ⁻¹' printedCommonWindow c,
      ∀ y ∈ printedCommonWindow c ×ˢ univ,
        (x ∈ chart.source ∨ y ∈ chart.target) →
          ((x, y) ∈ closure (printedCommonWindowGraph h c) ↔
            x ∈ chart.source ∧ chart x = y)) e)

open MarkedCompactFibreSeam (canonicalPatchParameter)
open MarkedFullBaseCentredLift (centredLiftChart)
open MarkedFullBaseCentredChart in
open MarkedFullBaseGlobalSheet in
open Path.Homotopic.Quotient in
set_option maxHeartbeats 400000 in
private theorem window_sheet_has_endpoint
    (hcover : IsCoveringMap projection) (h : PrintedFibreMonodromyAgreement)
    (c : B) (w : Sheets) (hw : (projection w).val.1 ∈ printedCommonWindow c) :
    ∃ y ∈ printedCommonWindow c ×ˢ (univ : Set (centreCover c).C),
      (attach (.inl w), y) ∈ printedCommonWindowGraph h c := by
  obtain ⟨v, hv, he⟩ := hw
  let u : pathComponent (canonicalPatchParameter c) := ⟨v, hv⟩
  let u₀ : pathComponent (canonicalPatchParameter c) :=
    ⟨canonicalPatchParameter c, Joined.refl _⟩
  let chart := centredLiftChart c (canonicalPatchParameter c)
  let P : C(ComponentChartTotal c (canonicalPatchParameter c), MarkedFullBaseDescent.Configuration) :=
    ⟨fun z ↦ (chart z).val, continuous_subtype_val.comp chart.continuous⟩
  let e := IsHomeomorph.homeomorph _ (centredChart_isHomeomorph c
    (powered_positions_separated c).1 (powered_positions_separated c).2)
  let q : CentredConfiguration c (radius c) := ⟨projection w, he ▸ v.property⟩
  let a := e.symm q
  have ha : (e a).val = projection w := congrArg Subtype.val (e.apply_symm_apply q)
  have hv' : a.1 = v :=
    Subtype.ext ((congrArg (fun z : MarkedFullBaseDescent.Configuration ↦ z.val.1) ha).trans he.symm)
  let b : (centreCover c).puncturedBase := ⟨a.2.val, by
    change a.2.val ∉ range (centreCover c).branch
    rw [centre_branch]
    exact a.2.property⟩
  let move : C(pathComponent (canonicalPatchParameter c), MarkedFullBaseDescent.Configuration) :=
    ⟨fun t ↦ (e (t.val, a.2)).val, continuous_subtype_val.comp
      (e.continuous.comp (continuous_subtype_val.prodMk continuous_const))⟩
  have hcentreSphere (s : OnePoint ℂ) :
      centredSphereMove c (canonicalPatchParameter c) s = s := by
    induction s using OnePoint.rec with
    | infty => rfl
    | coe z =>
      change OnePoint.some (b65x_round _ _ _ z) = OnePoint.some z
      have hzero :
          (fun j ↦ MarkedFullBaseChart.position (canonicalPatchParameter c).val j -
            MarkedFullBaseChart.position c j) =
            (0 : Fin 20 → ℂ) := funext fun j ↦ sub_self _
      rw [b65x_round, hzero, b65x_pushList_zero]
  have hcentre : move u₀ = includeCentre c b :=
    Subtype.ext (Prod.ext rfl (hcentreSphere a.2.val))
  have hmove : move u = projection w := by
    change (e (v, a.2)).val = _
    rw [← hv']
    exact ha
  letI : PathConnectedSpace (pathComponent (canonicalPatchParameter c)) :=
    isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent
  let d := PathConnectedSpace.somePath u₀ u
  let D := (mk (d.map move.continuous)).cast hcentre.symm hmove.symm
  obtain ⟨w₀, hw₀⟩ := (hcover.monodromy_bijective D).2
    (⟨w, rfl⟩ : projection ⁻¹' {projection w})
  obtain ⟨k, hk⟩ := vertical_orbit_exhaustion hcover c b w₀.val w₀.property
  let cov := (centreCover c).puncturedMap_isQuotientCoveringMap.isCoveringMap
  let lift := cov.monodromy k (Classical.choose (h c))
  let z₀ : ComponentChartTotal c (canonicalPatchParameter c) := (u₀, lift.val)
  let z : ComponentChartTotal c (canonicalPatchParameter c) := (u, lift.val)
  have hz (t : pathComponent (canonicalPatchParameter c)) :
      P (t, lift.val) = move t := by
    change (e (t.val, _)).val = (e (t.val, a.2)).val
    apply congrArg (fun s : CentreComplement c ↦ (e (t.val, s)).val)
    have hl : (centreCover c).puncturedMap lift.val = b := lift.property
    exact Subtype.ext (congrArg (fun q : (centreCover c).puncturedBase ↦ q.val) hl)
  obtain ⟨r, hr⟩ := mk_surjective
    (cov.liftPathQuotient k (Classical.choose (h c)))
  let p₀ : Path (printedWindowAnchor h c) z₀ := (Path.refl u₀).prod r
  let p₁ : Path z₀ z := d.prod (Path.refl lift.val)
  let f : C((centreCover c).puncturedSurface, (centreCover c).puncturedBase) :=
    ⟨(centreCover c).puncturedMap, cov.continuous⟩
  have hf₀ : f (printedWindowAnchor h c).2 = centreInfinity c :=
    (Classical.choose (h c)).property
  have hf₁ : f lift.val = b := lift.property
  have he₀ : MarkedFullBaseDescent.infinitySection c = P (printedWindowAnchor h c) :=
    Subtype.ext (Prod.ext rfl ((hcentreSphere _).trans (congrArg Subtype.val hf₀)).symm)
  have he₁ : P z₀ = includeCentre c b := (hz u₀).trans hcentre
  have he₂ : P z = projection w := (hz u).trans hmove
  have hm : (mk r).map f = k.cast hf₀ hf₁ := by
    rw [hr]
    exact cov.map_liftPathQuotient k (Classical.choose (h c))
  have hvertical : (mk (p₀.map P.continuous)).cast he₀ he₁.symm =
      k.map (includeCentre c) := by
    have hp :
        (p₀.map P.continuous).cast he₀ he₁.symm =
        ((r.map f.continuous).map (includeCentre c).continuous).cast
          (congrArg (includeCentre c) hf₀).symm (congrArg (includeCentre c) hf₁).symm := by
      apply Path.ext
      funext t
      exact Subtype.ext (Prod.ext rfl (hcentreSphere (f (r t)).val))
    have hmk := congrArg (fun q : Path (MarkedFullBaseDescent.infinitySection c)
      (includeCentre c b) ↦ mk q) hp
    change (mk (p₀.map P.continuous)).cast he₀ he₁.symm =
      (((mk r).map f).map (includeCentre c)).cast
        (congrArg (includeCentre c) hf₀).symm (congrArg (includeCentre c) hf₁).symm at hmk
    refine hmk.trans ((congrArg (fun q : Path.Homotopic.Quotient
      (f (printedWindowAnchor h c).2) (f lift.val) ↦ (q.map (includeCentre c)).cast
        (congrArg (includeCentre c) hf₀).symm (congrArg (includeCentre c) hf₁).symm) hm).trans ?_)
    rw [Path.Homotopic.Quotient.map_cast, Path.Homotopic.Quotient.cast_cast]
    exact cast_rfl_rfl _
  have hhorizontal : (mk (p₁.map P.continuous)).cast he₁.symm he₂.symm = D := by
    change (mk (p₁.map P.continuous)).cast he₁.symm he₂.symm =
      (mk (d.map move.continuous)).cast hcentre.symm hmove.symm
    rw [← mk_cast, ← mk_cast]
    apply congrArg mk
    apply Path.ext
    exact funext fun t ↦ hz (d t)
  have hpath : (mk ((p₀.trans p₁).map P.continuous)).cast he₀ he₂.symm =
      (k.map (includeCentre c)).trans D := by
    rw [Path.map_trans, ← mk_cast, Path.cast_trans _ _ he₀ he₁.symm he₂.symm]
    exact congrArg₂ Path.Homotopic.Quotient.trans hvertical hhorizontal
  have hs : PathSubgroupCover.sheet sheetSubgroup
      ((infinityPath c).trans ((k.map (includeCentre c)).trans D)) = w := by
    let stem := (infinityPath c).trans (k.map (includeCentre c))
    calc
      _ = PathSubgroupCover.sheet sheetSubgroup (stem.trans D) :=
        congrArg (PathSubgroupCover.sheet sheetSubgroup)
          (Path.Homotopic.Quotient.trans_assoc _ _ _).symm
      _ = (hcover.monodromy D ⟨PathSubgroupCover.sheet sheetSubgroup stem, rfl⟩).val :=
        (PathSubgroupCover.monodromy_sheet sheetSubgroup hcover stem D).symm
      _ = (hcover.monodromy D w₀).val := congrArg
        (fun w' : projection ⁻¹' {includeCentre c b} ↦ (hcover.monodromy D w').val)
        (Subtype.ext hk)
      _ = w := congrArg Subtype.val hw₀
  have hend : printedWindowEndpoint h c z (p₀.trans p₁) = attach (.inl w) := by
    have hsCast {s t : MarkedFullBaseDescent.Configuration} (hst : t = s)
        (q : Path.Homotopic.Quotient (MarkedFullBaseDescent.infinitySection c) s) :
        PathSubgroupCover.sheet sheetSubgroup ((infinityPath c).trans (q.cast rfl hst)) =
          PathSubgroupCover.sheet sheetSubgroup ((infinityPath c).trans q) := by
      subst t
      rw [cast_rfl_rfl]
    change attach (.inl (PathSubgroupCover.sheet sheetSubgroup
      ((infinityPath c).trans ((mk ((p₀.trans p₁).map P.continuous)).cast he₀ rfl)))) = _
    apply congrArg (fun w' ↦ attach (.inl w'))
    calc
      _ = PathSubgroupCover.sheet sheetSubgroup
          ((infinityPath c).trans
            (((mk ((p₀.trans p₁).map P.continuous)).cast he₀ rfl).cast rfl he₂.symm)) :=
        (hsCast he₂.symm _).symm
      _ = w := by
        rw [Path.Homotopic.Quotient.cast_cast]
        exact (congrArg (fun q ↦ PathSubgroupCover.sheet sheetSubgroup
          ((infinityPath c).trans q)) hpath).trans hs
  exact ⟨(u.val.val, z.2.val), ⟨⟨v, hv, rfl⟩, mem_univ _⟩,
    z, p₀.trans p₁, hend.symm, rfl⟩

private theorem puncturedDisc_zero_mem_closure :
    zeroDisc ∈ closure {z : PowerDisc.Disc | z.val ≠ 0} := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let t := min (ε / 2) (1 / 2)
  have ht : 0 < t := lt_min (by linarith) (by norm_num)
  have ht₁ : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have htε : t < ε := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨⟨(t : ℂ), ?_⟩, ?_, ?_⟩
  · simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using ht₁
  · change (t : ℂ) ≠ 0
    exact_mod_cast ht.ne'
  · change dist (0 : ℂ) (t : ℂ) < ε
    simpa only [dist_zero_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using htε

set_option maxHeartbeats 400000 in
/-- Every source point over the window has a partner in the relative closure.
Source: the moving filled patches and density of the punctured disc. -/
theorem printed_common_window_source_closure_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (c : B)
    (x : Total) (hx : x ∈ (Prod.fst ∘ baseMap) ⁻¹' printedCommonWindow c) :
    ∃ y ∈ printedCommonWindow c ×ˢ (univ : Set (centreCover c).C),
      (x, y) ∈ closure (printedCommonWindowGraph h c) := by
  let F : Total × (centreCover c).C → Total × (B × (centreCover c).C) :=
    fun q ↦ (q.1, ((baseMap q.1).1, q.2))
  have hF : Continuous F :=
    continuous_fst.prodMk ((compact_total_continuous_aux.fst.comp continuous_fst).prodMk
      continuous_snd)
  let S := Prod.fst '' (F ⁻¹' closure (printedCommonWindowGraph h c))
  have hS : IsClosed S :=
    isClosedMap_fst_of_compactSpace _ (isClosed_closure.preimage hF)
  have hsheet (w : Sheets) (hw : (MarkedFullBaseGlobalSheet.projection w).val.1 ∈
      printedCommonWindow c) : attach (.inl w) ∈ S := by
    obtain ⟨_, _, z, p, hwp, _⟩ := window_sheet_has_endpoint hcover h c w hw
    have hb : (baseMap (attach (.inl w))).1 = z.1.val.val :=
      congrArg (fun x ↦ (baseMap x).1) hwp
    refine ⟨(attach (.inl w), z.2.val), subset_closure ?_, rfl⟩
    exact ⟨z, p, hwp, Prod.ext hb rfl⟩
  have hxS : x ∈ S := by
    rcases representative x with ⟨w, rfl⟩ | ⟨a, u, rfl⟩
    · exact hsheet w hx
    let f : PowerDisc.Disc → Total := fun z ↦ patchMap a (u, z)
    have hf : Continuous f :=
      continuous_coinduced_rng.comp
        (continuous_inr.comp ((continuous_sigmaMk (i := a)).comp
          (continuous_const.prodMk continuous_id)))
    have hparam : u.val.val ∈ printedCommonWindow c := by
      change (baseMap (patchMap a (u, zeroDisc))).1 ∈ printedCommonWindow c at hx
      rw [MarkedCompactTotalProofs.baseMap_patchMap] at hx
      exact hx
    apply closure_minimal _ (hS.preimage hf) puncturedDisc_zero_mem_closure
    intro z hz
    let w : PowerDisc.Punctured := ⟨z.val, hz, z.property⟩
    have hseam : attach (.inl (seam a (u, w))) = f z := by
      apply Quotient.sound
      change pointLabel (.inl (seam a (u, w))) = pointLabel (.inr ⟨a, u, z⟩)
      simp only [pointLabel, dite_eq_right hz]
      rfl
    have hproj := congrArg (fun y ↦ (baseMap y).1) hseam
    change (MarkedFullBaseGlobalSheet.projection (seam a (u, w))).val.1 =
      (baseMap (patchMap a (u, z))).1 at hproj
    rw [MarkedCompactTotalProofs.baseMap_patchMap] at hproj
    change f z ∈ S
    rw [← hseam]
    apply hsheet
    rw [hproj]
    exact hparam
  obtain ⟨⟨x', y⟩, hy, he⟩ := hxS
  change x' = x at he
  subst x'
  change (x, ((baseMap x).1, y)) ∈ closure (printedCommonWindowGraph h c) at hy
  exact ⟨((baseMap x).1, y), ⟨hx, mem_univ y⟩, hy⟩

open MarkedFullBaseGlobalSheet
open MarkedFullBaseCentredChart
open Path.Homotopic.Quotient
open MarkedFullBaseDescent (Configuration infinitySection)
open MarkedCompactFibreProofs (map_path_trans infinity_loop_fixes)

private theorem window_centre_move (c : B) (z : OnePoint ℂ) :
    centredSphereMove c (canonicalPatchParameter c) z = z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change OnePoint.some (b65x_round _ _ _ z) = OnePoint.some z
    have hzero :
        (fun j ↦ MarkedFullBaseChart.position (canonicalPatchParameter c).val j -
          MarkedFullBaseChart.position c j) =
          (0 : Fin 20 → ℂ) := funext fun j ↦ sub_self _
    rw [b65x_round, hzero, b65x_pushList_zero]

namespace MarkedCompactCommonWindowProofs

/-- The static punctured product over the canonical parameter component of the common window.
Source: `MarkedFullBaseGlobalSheet.ComponentChartTotal` and `canonicalPatchParameter`. -/
abbrev WindowProduct (c : B) := ComponentChartTotal c (canonicalPatchParameter c)

/-- The component chart projection of the window product into the moving configuration space;
its sphere coordinate is `centredSphereMove` applied to the static covering map.
Source: `MarkedFullBaseCentredLift.centredLiftChart` (`componentChartProjection`). -/
def windowProjection (c : B) : C(WindowProduct c, Configuration) :=
  ⟨fun z ↦ (centredLiftChart c (canonicalPatchParameter c) z).val,
    continuous_subtype_val.comp (centredLiftChart c (canonicalPatchParameter c)).continuous⟩

private def windowTarget (c : B) (z : WindowProduct c) : B × (centreCover c).C :=
  (z.1.val.val, z.2.val)

private theorem window_projection_centre (c : B) (u : (centreCover c).puncturedSurface) :
    windowProjection c (⟨canonicalPatchParameter c, Joined.refl _⟩, u) =
      includeCentre c ((centreCover c).puncturedMap u) :=
  Subtype.ext (Prod.ext rfl (window_centre_move c _))

set_option maxHeartbeats 400000 in
/-- The window product lifts to the global sheets, starting at the infinity sheet.
Source: Hatcher, *Algebraic Topology*, §1.3, Proposition 1.33 (lifting criterion), through
`IsCoveringMap.existsUnique_continuousMap_lifts_of_range_le` and `exists_based_regular_lift_aux`. -/
theorem window_based_lift
    (hcover : IsCoveringMap projection) (h : PrintedFibreMonodromyAgreement)
    (c : B) :
    ∃ L : C(WindowProduct c, Sheets),
      L (printedWindowAnchor h c) = PathSubgroupCover.sheet sheetSubgroup (infinityPath c) ∧
      projection ∘ L = windowProjection c := by
  let P := windowProjection c
  let a := printedWindowAnchor h c
  let D := centreCover c
  let cov := D.puncturedMap_isQuotientCoveringMap.isCoveringMap
  let f : C(D.puncturedSurface, D.puncturedBase) := ⟨D.puncturedMap, cov.continuous⟩
  let b := canonicalPatchParameter c
  let v : C(pathComponent b, B) :=
    ⟨fun u ↦ u.val.val, continuous_subtype_val.comp continuous_subtype_val⟩
  let vert : C(D.puncturedSurface, ComponentChartTotal c b) :=
    ⟨fun u ↦ (a.1, u), continuous_const.prodMk continuous_id⟩
  let horiz : C(pathComponent b, ComponentChartTotal c b) :=
    ⟨fun u ↦ (u, a.2), continuous_id.prodMk continuous_const⟩
  have hv : P.comp vert = (includeCentre c).comp f := by
    apply DFunLike.ext
    exact window_projection_centre c
  have hh : P.comp horiz = infinitySection.comp v := by
    apply DFunLike.ext
    intro u
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rfl
    change centredSphereMove c u.val (f a.2).val = OnePoint.infty
    rw [show (f a.2).val = OnePoint.infty from
      congrArg Subtype.val (Classical.choose (h c)).property]
    rfl
  have ha : P a = infinitySection c := DFunLike.congr_fun hh a.1
  let w := PathSubgroupCover.sheet sheetSubgroup (infinityPath c)
  have hw : projection w = P a := ha.symm
  letI : PathConnectedSpace (pathComponent b) :=
    isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent
  letI : PathConnectedSpace D.puncturedSurface := D.puncturedSurface_pathConnected a.2
  letI : LocallyPathConnectedSpace B := (boundary_punctured 17).isOpen.locallyPathConnectedSpace
  letI : LocallyPathConnectedSpace (CentredParameters c (radius c)) :=
    (centredParameters_open c (radius c)).locallyPathConnectedSpace
  letI : LocallyPathConnectedSpace (pathComponent b) :=
    (IsOpen.pathComponent b).locallyPathConnectedSpace
  letI : ChartedSpace ℂ (OnePoint ℂ) := b4cov_sphChartedSpace
  letI : LocallyPathConnectedSpace D.C := ChartedSpace.locallyPathConnectedSpace ℂ D.C
  letI : LocallyPathConnectedSpace D.puncturedSurface :=
    ((finite_range D.branch).isClosed.isOpen_compl.preimage
      D.holomorphic_map.continuous).locallyPathConnectedSpace
  obtain ⟨V, hV₀, hV⟩ := exists_based_regular_lift_aux hcover h c
  obtain ⟨L, ⟨hL₀, hL⟩, _⟩ := hcover.existsUnique_continuousMap_lifts_of_range_le hw (by
    rintro _ ⟨l, rfl⟩
    apply mem_covering_range_of_fixed hcover ⟨w, hw⟩
    let q := Path.Homotopic.projLeft l.toPath
    let r := Path.Homotopic.projRight l.toPath
    have hsplit : l.toPath = (q.map horiz).trans (r.map vert) := by
      have hq : q.map horiz = Path.Homotopic.prod q (.refl a.2) := by
        obtain ⟨d, hd⟩ := mk_surjective q
        rw [← hd]
        exact congrArg mk (Path.ext (funext fun _ ↦ rfl))
      have hr : r.map vert = Path.Homotopic.prod (.refl a.1) r := by
        obtain ⟨d, hd⟩ := mk_surjective r
        rw [← hd]
        exact congrArg mk (Path.ext (funext fun _ ↦ rfl))
      rw [hq, hr, Path.Homotopic.comp_prod_eq_prod_comp, trans_refl, refl_trans]
      exact (Path.Homotopic.prod_projLeft_projRight l.toPath).symm
    have hhorizontal : hcover.monodromy ((q.map horiz).map P) ⟨w, hw⟩ = ⟨w, hw⟩ := by
      have hq : ((q.map horiz).map P).cast ha.symm ha.symm = (q.map v).map infinitySection := by
        obtain ⟨d, hd⟩ := mk_surjective q
        rw [← hd]
        change (mk ((d.map horiz.continuous).map P.continuous)).cast ha.symm ha.symm =
          mk ((d.map v.continuous).map infinitySection.continuous)
        rw [← mk_cast]
        exact congrArg mk (Path.ext (funext fun t ↦ DFunLike.congr_fun hh (d t)))
      apply Subtype.ext
      have hfix : (hcover.monodromy ((q.map v).map infinitySection) ⟨w, rfl⟩).val = w :=
        congrArg Subtype.val (infinity_loop_fixes hcover c (q.map v) ⟨w, rfl⟩)
      rw [← hq] at hfix
      exact (monodromy_cast_val hcover _ ha.symm ha.symm ⟨w, hw⟩).symm.trans hfix
    let π : C(Sheets, Configuration) := ⟨projection, hcover.continuous⟩
    have he (u : D.puncturedSurface) : P (vert u) = π (V u) :=
      (DFunLike.congr_fun hv u).trans (congrFun hV u).symm
    have hvertical : (hcover.monodromy ((r.map vert).map P) ⟨w, hw⟩).val = w := by
      have hr : (((r.map vert).map P).cast (he a.2).symm (he a.2).symm) =
          (r.map V).map π := by
        obtain ⟨d, hd⟩ := mk_surjective r
        rw [← hd]
        change (mk ((d.map vert.continuous).map P.continuous)).cast
          (he a.2).symm (he a.2).symm = mk ((d.map V.continuous).map π.continuous)
        rw [← mk_cast]
        exact congrArg mk (Path.ext (funext fun t ↦ he (d t)))
      have hw' : (⟨w, hw.trans (he a.2)⟩ : projection ⁻¹' {π (V a.2)}) = ⟨V a.2, rfl⟩ :=
        Subtype.ext hV₀.symm
      calc
        _ = (hcover.monodromy (((r.map vert).map P).cast (he a.2).symm (he a.2).symm)
              ⟨w, hw.trans (he a.2)⟩).val :=
          (monodromy_cast_val hcover _ (he a.2).symm (he a.2).symm ⟨w, hw⟩).symm
        _ = w := by
          rw [hr, hw']
          exact (congrArg Subtype.val (hcover.monodromy_map (r.map V))).trans hV₀
    change (hcover.monodromy (l.toPath.map P) ⟨w, hw⟩).val = w
    rw [hsplit, map_path_trans, hcover.monodromy_trans_apply, hhorizontal]
    exact hvertical)
  exact ⟨L, hL₀, hL⟩

set_option maxHeartbeats 400000 in
private theorem window_lift_injective
    (hcover : IsCoveringMap projection) (h : PrintedFibreMonodromyAgreement) (c : B)
    (L : C(WindowProduct c, Sheets))
    (hL₀ : L (printedWindowAnchor h c) =
      PathSubgroupCover.sheet sheetSubgroup (infinityPath c))
    (hL : projection ∘ L = windowProjection c) :
    Function.Injective L := by
  let D := centreCover c
  let a := printedWindowAnchor h c
  let v : C(D.puncturedSurface, WindowProduct c) :=
    ⟨fun z ↦ (a.1, z), continuous_const.prodMk continuous_id⟩
  let V := L.comp v
  have hV : projection ∘ V = includeCentre c ∘ D.puncturedMap :=
    funext fun u ↦ (congrFun hL (v u)).trans (window_projection_centre c u)
  have hV₀ : V a.2 = PathSubgroupCover.sheet sheetSubgroup (infinityPath c) := hL₀
  have hvertical : Function.Injective V := by
    intro u u' hu
    let x : CompactFibre c := ⟨attach (.inl (V u)), congrArg
      (fun p : Configuration ↦ p.val.1) (congrFun hV u)⟩
    have huGraph : (u.val, x) ∈ printedFibrePathGraph h c :=
      MarkedCompactFibreLocalGraphProofs.based_regular_lift_graph hcover h c V hV₀ hV u x rfl
    have huGraph' : (u'.val, x) ∈ printedFibrePathGraph h c :=
      MarkedCompactFibreLocalGraphProofs.based_regular_lift_graph hcover h c V hV₀ hV u' x
        (congrArg (fun w ↦ attach (.inl w)) hu)
    have hx : (baseMap x.val).2 ∉ range D.branch :=
      (congrArg (fun p : Configuration ↦ p.val.2) (congrFun hV u)).symm ▸ u.property
    obtain ⟨_, _, huniq⟩ := (punctured_fibre_path_graph_unique hcover h c).2 x hx
    exact Subtype.ext ((huniq u.val huGraph).trans (huniq u'.val huGraph').symm)
  rintro ⟨b, u⟩ ⟨b', u'⟩ he
  have hp : windowProjection c (b, u) = windowProjection c (b', u') :=
    (congrFun hL (b, u)).symm.trans ((congrArg projection he).trans (congrFun hL (b', u')))
  have hb : b' = b :=
    Subtype.ext (Subtype.ext (congrArg (fun p : Configuration ↦ p.val.1) hp.symm))
  subst b'
  let params := canonicalPatchParameter c
  let e := centredChart c (powered_positions_separated c).1 (powered_positions_separated c).2
  let f (z : D.puncturedSurface) : CentreComplement c :=
    ⟨(D.puncturedMap z).val, by
      rw [← centre_branch c]
      exact (D.puncturedMap z).property⟩
  have hf : f u = f u' := congrArg Prod.snd
    ((centredChart_isHomeomorph c (powered_positions_separated c).1
      (powered_positions_separated c).2).injective
        (show e (b.val, f u) = e (b.val, f u') from Subtype.ext hp))
  letI : PathConnectedSpace (pathComponent params) :=
    isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent
  let d := PathConnectedSpace.somePath b a.1
  let p := d.prod (Path.refl u)
  let p' := d.prod (Path.refl u')
  let π : C(Sheets, Configuration) := ⟨projection, hcover.continuous⟩
  have hπ : π.comp L = windowProjection c := DFunLike.ext _ _ (congrFun hL)
  have hz₀ : projection (L (b, u)) = projection (L (b, u')) := congrArg projection he
  have hproj : ∀ t : unitInterval, π (L (p t)) = π (L (p' t)) := by
    intro t
    change (π.comp L) (p t) = (π.comp L) (p' t)
    rw [hπ]
    exact congrArg (fun z ↦ (e ((d t).val, z)).val) hf
  have hz₁ : projection (V u) = projection (V u') := by
    have hh := hproj 1
    change π (L (d 1, u)) = π (L (d 1, u')) at hh
    rw [d.target] at hh
    exact hh
  let q := (mk (p.map L.continuous)).map π
  let q' := (mk (p'.map L.continuous)).map π
  have hq : q.cast hz₀.symm hz₁.symm = q' := by
    change (mk ((p.map L.continuous).map π.continuous)).cast hz₀.symm hz₁.symm =
      mk ((p'.map L.continuous).map π.continuous)
    rw [← mk_cast]
    apply congrArg mk
    exact Path.ext (funext hproj)
  have hm : (hcover.monodromy q ⟨L (b, u), rfl⟩).val =
      (hcover.monodromy q' ⟨L (b, u'), rfl⟩).val := by
    let w : projection ⁻¹' {projection (L (b, u))} := ⟨L (b, u), rfl⟩
    have hw : (⟨w.val, w.property.trans hz₀⟩ : projection ⁻¹'
        {projection (L (b, u'))}) = ⟨L (b, u'), rfl⟩ := Subtype.ext he
    rw [← hq, ← hw]
    exact (monodromy_cast_val hcover q hz₀.symm hz₁.symm w).symm
  exact Prod.ext rfl (hvertical
    ((congrArg Subtype.val (hcover.monodromy_map (mk (p.map L.continuous)))).symm.trans
      (hm.trans (congrArg Subtype.val (hcover.monodromy_map (mk (p'.map L.continuous)))))))

private theorem window_target_openEmbedding (c : B) : IsOpenEmbedding (windowTarget c) := by
  letI : LocallyPathConnectedSpace B := (boundary_punctured 17).isOpen.locallyPathConnectedSpace
  letI : LocallyPathConnectedSpace (CentredParameters c (radius c)) :=
    (centredParameters_open c (radius c)).locallyPathConnectedSpace
  have hparam : IsOpenEmbedding (fun u : pathComponent (canonicalPatchParameter c) ↦ u.val.val) :=
    (centredParameters_open c (radius c)).isOpenEmbedding_subtypeVal.comp
      (IsOpen.pathComponent _).isOpenEmbedding_subtypeVal
  letI : ChartedSpace ℂ (OnePoint ℂ) := b4cov_sphChartedSpace
  have hs : IsOpen ((centreCover c).puncturedSurface : Set (centreCover c).C) :=
    (finite_range (centreCover c).branch).isClosed.isOpen_compl.preimage
      (centreCover c).holomorphic_map.continuous
  exact hparam.prodMap hs.isOpenEmbedding_subtypeVal

private theorem window_projection_localHomeomorph (c : B) :
    IsLocalHomeomorph (windowProjection c) := by
  letI : LocallyPathConnectedSpace B := (boundary_punctured 17).isOpen.locallyPathConnectedSpace
  letI : LocallyPathConnectedSpace (CentredParameters c (radius c)) :=
    (centredParameters_open c (radius c)).locallyPathConnectedSpace
  let b := canonicalPatchParameter c
  have hw : IsOpen (windowComponent c b) := by
    have he : windowComponent c b =
        (fun x : Configuration ↦ x.val.1) ⁻¹' printedCommonWindow c := by
      ext x
      constructor
      · rintro ⟨hx, hx'⟩
        exact ⟨⟨x.val.1, hx⟩, hx', rfl⟩
      · rintro ⟨⟨v, hv⟩, hm, he⟩
        change v = x.val.1 at he
        subst v
        exact ⟨hv, hm⟩
    rw [he]
    exact (printedCommonWindow_isOpen c).preimage (continuous_fst.comp continuous_subtype_val)
  exact hw.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
    (component_covering c (powered_positions_separated c).1
      (powered_positions_separated c).2 b).isLocalHomeomorph

set_option maxHeartbeats 400000 in
/-- Every graph endpoint of the printed common window is the attached value of a based lift.
Source: Hatcher, *Algebraic Topology*, §1.3, Proposition 1.34 (uniqueness of lifts), through
`PathSubgroupCover.monodromy_sheet`. -/
theorem window_endpoint_of_lift
    (hcover : IsCoveringMap projection) (h : PrintedFibreMonodromyAgreement) (c : B)
    (L : C(WindowProduct c, Sheets))
    (hL₀ : L (printedWindowAnchor h c) =
      PathSubgroupCover.sheet sheetSubgroup (infinityPath c))
    (hL : projection ∘ L = windowProjection c)
    (z : WindowProduct c) (p : Path (printedWindowAnchor h c) z) :
    printedWindowEndpoint h c z p = attach (.inl (L z)) := by
  let a := printedWindowAnchor h c
  let π : C(Sheets, Configuration) := ⟨projection, hcover.continuous⟩
  have hstart : infinitySection c = windowProjection c a :=
    ((window_projection_centre c a.2).trans
      (congrArg (includeCentre c) (Classical.choose (h c)).property)).symm
  let q := mk ((p.map (windowProjection c).continuous).cast hstart rfl)
  have hb : projection (L a) = infinitySection c := congrArg projection hL₀
  have he : projection (L z) = windowProjection c z := congrFun hL z
  have hq : ((mk (p.map L.continuous)).map π).cast hb.symm he.symm = q := by
    change (mk ((p.map L.continuous).map π.continuous)).cast hb.symm he.symm = q
    rw [← mk_cast]
    apply congrArg mk
    exact Path.ext (funext fun t ↦ congrFun hL (p t))
  have hm := monodromy_cast_val hcover ((mk (p.map L.continuous)).map π)
    hb.symm he.symm ⟨L a, rfl⟩
  rw [hq] at hm
  have hw : (⟨L a, hb⟩ : projection ⁻¹' {infinitySection c}) =
      ⟨PathSubgroupCover.sheet sheetSubgroup (infinityPath c), rfl⟩ := Subtype.ext hL₀
  change (hcover.monodromy q ⟨L a, hb⟩).val = _ at hm
  rw [hw] at hm
  apply congrArg (fun w ↦ attach (.inl w))
  exact (PathSubgroupCover.monodromy_sheet sheetSubgroup hcover (infinityPath c) q).symm.trans
    (hm.trans (congrArg Subtype.val (hcover.monodromy_map (mk (p.map L.continuous)))))

end MarkedCompactCommonWindowProofs

private theorem strip_closure_forward {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] (f : OpenPartialHomeomorph X Y) (S : Set (X × Y))
    (hS : ∀ x y, (x, y) ∈ S → x ∈ f.source → f x = y)
    {a : X} {b : Y} (hab : (a, b) ∈ closure S) (ha : a ∈ f.source) : f a = b := by
  by_contra hne
  obtain ⟨U, V, hU, hV, haU, hbV, hdisj⟩ := t2_separation hne
  obtain ⟨⟨u, v⟩, huv, hmem⟩ := mem_closure_iff.mp hab _
    ((f.continuousOn.isOpen_inter_preimage f.open_source hU).prod hV) ⟨⟨ha, haU⟩, hbV⟩
  exact Set.disjoint_left.mp hdisj (show f u ∈ U from huv.1.2)
    ((hS u v hmem huv.1.1).symm ▸ huv.2)

private theorem strip_contains_closure {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] (e : OpenPartialHomeomorph X Y) (R : Set (X × Y))
    (hR : ∀ x y, (x, y) ∈ R → (x ∈ e.source ∨ y ∈ e.target) →
      x ∈ e.source ∧ e x = y)
    {x : X} {y : Y} (hxy : (x, y) ∈ closure R)
    (hstrip : x ∈ e.source ∨ y ∈ e.target) : x ∈ e.source ∧ e x = y := by
  rcases hstrip with hs | ht
  · exact ⟨hs, strip_closure_forward e R (fun x y h hs ↦ (hR x y h (Or.inl hs)).2) hxy hs⟩
  have hswap : (y, x) ∈ closure (Prod.swap '' R) :=
    image_closure_subset_closure_image continuous_swap ⟨(x, y), hxy, rfl⟩
  have hsymm : e.symm y = x := strip_closure_forward e.symm (Prod.swap '' R) (by
    rintro v u ⟨⟨u', v'⟩, hmem, he⟩ hv
    change (v', u') = (v, u) at he
    have hu' : u' = u := congrArg Prod.snd he
    have hv' : v' = v := congrArg Prod.fst he
    subst u' v'
    obtain ⟨hu, huv⟩ := hR u v hmem (Or.inr hv)
    exact (congrArg e.symm huv).symm.trans (e.left_inv hu)) hswap ht
  exact ⟨hsymm ▸ e.map_target ht, hsymm ▸ e.right_inv ht⟩

set_option maxHeartbeats 400000 in
/-- A regular printed point has a two-sided strip.
Source: centred_sheet_restriction and uniqueness of lifted paths. -/
theorem printed_common_window_regular_strip_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (c : B)
    (y : B × (centreCover c).C) (hy : y.1 ∈ printedCommonWindow c)
    (hbranch : (centreCover c).map y.2 ∉ range (centreCover c).branch) :
    ∃ e : OpenPartialHomeomorph Total (B × (centreCover c).C),
      Good(h, c, e) ∧ y ∈ e.target := by
  obtain ⟨L, hL₀, hL⟩ := MarkedCompactCommonWindowProofs.window_based_lift hcover h c
  let A : MarkedCompactCommonWindowProofs.WindowProduct c → Total := fun z ↦ attach (.inl (L z))
  let T := MarkedCompactCommonWindowProofs.windowTarget c
  have hA : IsOpenEmbedding A := globalAttachment_openEmbedding.comp
    (((hL.symm ▸ MarkedCompactCommonWindowProofs.window_projection_localHomeomorph c).of_comp
      hcover.isLocalHomeomorph L.continuous).isOpenEmbedding_of_injective
        (MarkedCompactCommonWindowProofs.window_lift_injective hcover h c L hL₀ hL))
  have hT := MarkedCompactCommonWindowProofs.window_target_openEmbedding c
  obtain ⟨b, hb, hby⟩ := hy
  let z : MarkedCompactCommonWindowProofs.WindowProduct c := (⟨b, hb⟩, ⟨y.2, hbranch⟩)
  have hz : T z = y := Prod.ext hby rfl
  letI : Nonempty (MarkedCompactCommonWindowProofs.WindowProduct c) := ⟨z⟩
  let a := hA.toOpenPartialHomeomorph A
  let t := hT.toOpenPartialHomeomorph T
  let e := a.symm.trans t
  have hs : e.source = range A := by
    simp only [e, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      a, t, IsOpenEmbedding.toOpenPartialHomeomorph_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target, preimage_univ, inter_univ]
  have ht : e.target = range T := by
    simp only [e, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      a, t, IsOpenEmbedding.toOpenPartialHomeomorph_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target, preimage_univ, inter_univ]
  have he (w : MarkedCompactCommonWindowProofs.WindowProduct c) : e (A w) = T w := by
    change t (a.symm (A w)) = T w
    rw [hA.toOpenPartialHomeomorph_left_inv]
    exact congrFun (hT.toOpenPartialHomeomorph_apply T) w
  have hbase (w : MarkedCompactCommonWindowProofs.WindowProduct c) :
      (baseMap (A w)).1 = (T w).1 :=
    congrArg (fun q : Configuration ↦ q.val.1) (congrFun hL w)
  have hparam (w : MarkedCompactCommonWindowProofs.WindowProduct c) :
      (T w).1 ∈ printedCommonWindow c :=
    ⟨w.1.val, w.1.property, rfl⟩
  refine ⟨e, ⟨?_, ?_, ?_⟩, ht.symm ▸ ⟨z, hz⟩⟩
  · rw [hs]
    rintro _ ⟨w, rfl⟩
    change (baseMap (A w)).1 ∈ printedCommonWindow c
    rw [hbase]
    exact hparam w
  · rw [ht]
    rintro _ ⟨w, rfl⟩
    exact ⟨hparam w, mem_univ _⟩
  intro x _ v _ hstrip
  letI : T2Space Total := compact_total_t2_aux hcover
  constructor
  · apply fun hcl ↦ strip_contains_closure e _ ?_ hcl hstrip
    rintro x' y' ⟨w, p, hx', hy'⟩ _
    rw [MarkedCompactCommonWindowProofs.window_endpoint_of_lift hcover h c L hL₀ hL] at hx'
    change x' = A w at hx'
    exact ⟨hs.symm ▸ ⟨w, hx'.symm⟩, (congrArg e hx').trans ((he w).trans hy'.symm)⟩
  · rintro ⟨hx, rfl⟩
    rw [hs] at hx
    obtain ⟨w, rfl⟩ := hx
    rw [he]
    letI : PathConnectedSpace (pathComponent (canonicalPatchParameter c)) :=
      isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent
    letI : PathConnectedSpace (centreCover c).puncturedSurface :=
      (centreCover c).puncturedSurface_pathConnected w.2
    let p := PathConnectedSpace.somePath (printedWindowAnchor h c) w
    exact subset_closure ⟨w, p,
      (MarkedCompactCommonWindowProofs.window_endpoint_of_lift hcover h c L hL₀ hL w p).symm, rfl⟩

open MarkedCompactFibreSeam (fillCoordinate puncturedCoordinate signedPatchCoordinate
  patch_through_marked_sheet_aux)
open MarkedMovingDiscFill (movingDiscChart discModelPoint discSheetProjection)

private theorem window_patch_projection (a : Patch)
    (q : pathComponent a.parameter × PowerDisc.Punctured) :
    projection (seam a q) =
      movingDiscChart a.centre (powered_positions_separated a.centre).1
        (powered_positions_separated a.centre).2 a.parameter a.label
          (PowerDisc.puncturedProjection _ (k := 2) (by decide) q) := by
  have hp := (a.comparison q).val.property
  change projection (seam a q) =
    movingDiscChart a.centre (powered_positions_separated a.centre).1
      (powered_positions_separated a.centre).2 a.parameter a.label
        (discSheetProjection a.sheet (a.comparison q)) at hp
  rw [a.over_base] at hp
  exact hp

set_option maxHeartbeats 400000 in
private theorem window_branch_embeddings
    (hcover : IsCoveringMap projection) (h : PrintedFibreMonodromyAgreement) (c : B)
    (L : C(MarkedCompactCommonWindowProofs.WindowProduct c, Sheets))
    (hL : projection ∘ L = MarkedCompactCommonWindowProofs.windowProjection c)
    (j : Fin 20) (x : (centreCover c).C) (hx : (centreCover c).map x = (centreCover c).branch j) :
    let Params := pathComponent (canonicalPatchParameter c)
    ∃ (A : Params × PowerDisc.Disc → Total)
      (T : Params × PowerDisc.Disc → B × (centreCover c).C),
      IsOpenEmbedding A ∧ IsOpenEmbedding T ∧
      (∀ b, (baseMap (A b)).1 = b.1.val.val ∧ (T b).1 = b.1.val.val) ∧
      (∀ u : Params, T (u, zeroDisc) = (u.val.val, x)) ∧
      (∀ u : Params, ¬ ∃ w : Sheets, A (u, zeroDisc) = attach (.inl w)) ∧
      (∀ u : Params, ∀ z : PowerDisc.Disc, z.val ≠ 0 →
        ∃ w : MarkedCompactCommonWindowProofs.WindowProduct c, A (u, z) = attach (.inl (L w)) ∧
          T (u, z) = MarkedCompactCommonWindowProofs.windowTarget c w) := by
  intro Params
  let D := centreCover c
  let b := canonicalPatchParameter c
  let u₀ : Params := ⟨b, Joined.refl _⟩
  obtain ⟨f, d, hfOpen, hdOpen, hf₀, hd₀, hd, hf⟩ :=
    MarkedCompactFibreLocalGraphProofs.printed_centre_square_open_disc c j x hx
  let square (z : PowerDisc.Punctured) : PowerDisc.Punctured :=
    ⟨(d (fillCoordinate z)).val ^ 2, pow_ne_zero _ (hd _ z.property.1), by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (d (fillCoordinate z)).property (by decide)⟩
  let move := movingDiscChart c (powered_positions_separated c).1
    (powered_positions_separated c).2 b j
  have hm (z : PowerDisc.Punctured) :
      (move (u₀, square z)).val = (c, D.map (f (fillCoordinate z))) := by
    refine Prod.ext rfl ?_
    change centredSphereMove c b
      ((MarkedFullBaseChart.position c j + (radius c : ℂ) * (d (fillCoordinate z)).val ^ 2 : ℂ) :
        OnePoint ℂ) = _
    rw [window_centre_move, hf]
  have hregular (z : PowerDisc.Punctured) : f (fillCoordinate z) ∈ D.puncturedSurface := by
    have hp := (move (u₀, square z)).property
    rw [hm] at hp
    change D.map (f (fillCoordinate z)) ∉ range D.branch
    rw [centre_branch c]
    exact hp
  let F : Params × PowerDisc.Punctured → MarkedCompactCommonWindowProofs.WindowProduct c :=
    fun q ↦ (q.1, ⟨f (fillCoordinate q.2), hregular q.2⟩)
  let z₀ : PowerDisc.Punctured := ⟨1 / 2, by norm_num [norm_div, Complex.norm_two]⟩
  have hanchor : projection (L (F (u₀, z₀))) = move (u₀, square z₀) := by
    rw [show projection (L (F (u₀, z₀))) =
      MarkedCompactCommonWindowProofs.windowProjection c (F (u₀, z₀)) from congrFun hL _]
    apply Subtype.ext
    rw [hm]
    exact congrArg Subtype.val
      (MarkedCompactCommonWindowProofs.window_projection_centre c (F (u₀, z₀)).2)
  obtain ⟨⟨a, p, k, w, cmp, hc, ho⟩, ha, hp, hj, hu, hsq, hseam⟩ :=
    patch_through_marked_sheet_aux hcover h c j (square z₀) (L (F (u₀, z₀))) hanchor
  dsimp only at ha hp hj
  subst a k
  have hp' : p = b := Subtype.ext hp
  subst p
  let a : Patch := ⟨c, b, j, w, cmp, hc, ho⟩
  let r := (discModelPoint w).2
  let t := (d (fillCoordinate z₀)).val
  have hroot : r.val = t ∨ r.val = -t := by
    have hs : r.val ^ 2 = t ^ 2 := hsq
    have hz : (r.val - t) * (r.val + t) = 0 := by
      calc
        _ = r.val ^ 2 - t ^ 2 := by ring
        _ = 0 := sub_eq_zero.mpr hs
    exact (mul_eq_zero.mp hz).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  have hsign : ∃ flip : Bool, (signedPatchCoordinate flip d (fillCoordinate z₀)).val = r.val := by
    rcases hroot with h | h
    · exact ⟨false, h.symm⟩
    · refine ⟨true, ?_⟩
      change (-1 : ℂ) * t = r.val
      rw [neg_one_mul, h]
  obtain ⟨flip, hflip⟩ := hsign
  let g := signedPatchCoordinate flip d
  have hgOpen : IsOpenEmbedding g := by
    cases flip
    · exact hdOpen
    · exact (PowerDisc.rotation (-1) (by norm_num)).isOpenEmbedding.comp hdOpen
  have hg₀ : g zeroDisc = zeroDisc := by
    cases flip
    · exact hd₀
    · apply Subtype.ext
      change (-1 : ℂ) * (d zeroDisc).val = 0
      have hd₀' : (d zeroDisc).val = (0 : ℂ) := congrArg Subtype.val hd₀
      rw [hd₀', mul_zero]
  have hg (z : PowerDisc.Disc) (hz : z.val ≠ 0) : (g z).val ≠ 0 := by
    cases flip
    · exact hd z hz
    · exact mul_ne_zero (by norm_num : (-1 : ℂ) ≠ 0) (hd z hz)
  have hg2 (z : PowerDisc.Disc) : (g z).val ^ 2 = (d z).val ^ 2 := by
    cases flip
    · rfl
    · change ((-1 : ℂ) * (d z).val) ^ 2 = _
      rw [neg_one_mul, neg_sq]
  let S : Params × PowerDisc.Punctured → Sheets :=
    fun q ↦ seam a (q.1, puncturedCoordinate g hg q.2)
  have hmatch : S (u₀, z₀) = L (F (u₀, z₀)) := by
    change seam a (u₀, puncturedCoordinate g hg z₀) = _
    have hcoord : (u₀, puncturedCoordinate g hg z₀) = discModelPoint w :=
      Prod.ext (Subtype.ext hu.symm) (Subtype.ext hflip)
    rw [hcoord]
    exact hseam
  have hproject : projection ∘ S = projection ∘ (L ∘ F) := by
    funext q
    change projection (seam a (q.1, puncturedCoordinate g hg q.2)) = projection (L (F q))
    rw [window_patch_projection, show projection (L (F q)) =
      MarkedCompactCommonWindowProofs.windowProjection c (F q) from congrFun hL _]
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change centredSphereMove c q.1.val ((MarkedFullBaseChart.position c j +
      (radius c : ℂ) * (g (fillCoordinate q.2)).val ^ 2 : ℂ) : OnePoint ℂ) =
      centredSphereMove c q.1.val (D.map (f (fillCoordinate q.2)))
    rw [hg2, hf]
  have hfill : Continuous fillCoordinate := continuous_subtype_val.subtype_mk _
  have hF : Continuous F := continuous_fst.prodMk
    ((f.continuous.comp (hfill.comp continuous_snd)).subtype_mk _)
  have hS : Continuous S := (continuous_seam a).comp (continuous_fst.prodMk
    ((continuous_subtype_val.comp (g.continuous.comp (hfill.comp continuous_snd))).subtype_mk _))
  letI : PathConnectedSpace Params :=
    isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent
  letI : PathConnectedSpace PowerDisc.Punctured := MarkedCompactFibreSeam.punctured_pathConnected
  have hseams := hcover.eq_of_comp_eq hS (L.continuous.comp hF) hproject (u₀, z₀) hmatch
  let A : Params × PowerDisc.Disc → Total := fun q ↦ patchMap a (q.1, g q.2)
  let T : Params × PowerDisc.Disc → B × D.C := fun q ↦ (q.1.val.val, f q.2)
  have hpatch : IsOpenEmbedding (patchMap a) :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_coinduced_rng.comp (continuous_inr.comp continuous_sigmaMk))
      (patchMap_injective a) (patchMap_open hcover a)
  letI : LocallyPathConnectedSpace B := (boundary_punctured 17).isOpen.locallyPathConnectedSpace
  letI : LocallyPathConnectedSpace (CentredParameters c (radius c)) :=
    (centredParameters_open c (radius c)).locallyPathConnectedSpace
  have hparam : IsOpenEmbedding (fun u : Params ↦ u.val.val) :=
    (centredParameters_open c (radius c)).isOpenEmbedding_subtypeVal.comp
      (IsOpen.pathComponent b).isOpenEmbedding_subtypeVal
  refine ⟨A, T, hpatch.comp (IsOpenEmbedding.id.prodMap hgOpen), hparam.prodMap hfOpen,
    ?_, ?_, ?_, ?_⟩
  · intro q
    exact ⟨congrArg Prod.fst (MarkedCompactTotalProofs.baseMap_patchMap a (q.1, g q.2)), rfl⟩
  · intro u
    exact Prod.ext rfl hf₀
  · rintro u ⟨w, he⟩
    have hh : pointLabel (.inr ⟨a, u, g zeroDisc⟩) = pointLabel (.inl w) := Quotient.exact he
    simp only [hg₀, pointLabel, show zeroDisc.val = 0 from rfl, dite_true, Sum.inr_ne_inl] at hh
  · intro u z hz
    let p : PowerDisc.Punctured := ⟨z.val, hz, z.property⟩
    refine ⟨F (u, p), ?_, rfl⟩
    change patchMap a (u, g z) = attach (.inl (L (F (u, p))))
    have hattach : patchMap a (u, g z) = attach (.inl (S (u, p))) := by
      apply Quotient.sound
      change pointLabel (.inr ⟨a, u, g z⟩) =
        pointLabel (.inl (seam a (u, puncturedCoordinate g hg p)))
      simp only [pointLabel, dite_eq_right (hg z hz)]
      rfl
    exact hattach.trans (congrArg (fun w ↦ attach (.inl w)) (congrFun hseams (u, p)))

set_option maxHeartbeats 400000 in
/-- A printed point over a branch value has a two-sided strip.
Source: Forster, Lectures on Riemann Surfaces, §§2 and 4. -/
theorem printed_common_window_branch_strip_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (c : B)
    (y : B × (centreCover c).C) (hy : y.1 ∈ printedCommonWindow c)
    (hbranch : (centreCover c).map y.2 ∈ range (centreCover c).branch) :
    ∃ e : OpenPartialHomeomorph Total (B × (centreCover c).C),
      Good(h, c, e) ∧ y ∈ e.target := by
  obtain ⟨j, hj⟩ := hbranch
  obtain ⟨L, hL₀, hL⟩ := MarkedCompactCommonWindowProofs.window_based_lift hcover h c
  have hLi := MarkedCompactCommonWindowProofs.window_lift_injective hcover h c L hL₀ hL
  obtain ⟨A, T, hA, hT, hbase, hcentre, hfilled, hpunctured⟩ :=
    window_branch_embeddings hcover h c L hL j y.2 hj.symm
  obtain ⟨b, hb, hby⟩ := hy
  let u : pathComponent (canonicalPatchParameter c) := ⟨b, hb⟩
  have hyT : T (u, zeroDisc) = y := (hcentre u).trans (Prod.ext hby rfl)
  letI : Nonempty (pathComponent (canonicalPatchParameter c) × PowerDisc.Disc) := ⟨u, zeroDisc⟩
  let a := hA.toOpenPartialHomeomorph A
  let t := hT.toOpenPartialHomeomorph T
  let e := a.symm.trans t
  have hs : e.source = range A := by
    simp only [e, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      a, t, IsOpenEmbedding.toOpenPartialHomeomorph_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target, preimage_univ, inter_univ]
  have ht : e.target = range T := by
    simp only [e, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      a, t, IsOpenEmbedding.toOpenPartialHomeomorph_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target, preimage_univ, inter_univ]
  have he (w : pathComponent (canonicalPatchParameter c) × PowerDisc.Disc) : e (A w) = T w := by
    change t (a.symm (A w)) = T w
    rw [hA.toOpenPartialHomeomorph_left_inv]
    exact congrFun (hT.toOpenPartialHomeomorph_apply T) w
  have hparam (v : pathComponent (canonicalPatchParameter c)) :
      v.val.val ∈ printedCommonWindow c := ⟨v.val, v.property, rfl⟩
  have hTi := (MarkedCompactCommonWindowProofs.window_target_openEmbedding c).injective
  have hAi := globalAttachment_openEmbedding.injective
  have hgraph (x' : Total) (y' : B × (centreCover c).C)
      (hmem : (x', y') ∈ printedCommonWindowGraph h c)
      (hstrip : x' ∈ e.source ∨ y' ∈ e.target) :
      x' ∈ e.source ∧ e x' = y' := by
    obtain ⟨w, p, hx', hy'⟩ := hmem
    rw [MarkedCompactCommonWindowProofs.window_endpoint_of_lift hcover h c L hL₀ hL] at hx'
    change y' = MarkedCompactCommonWindowProofs.windowTarget c w at hy'
    rcases hstrip with hsrc | htgt
    · rw [hs] at hsrc
      obtain ⟨⟨v, z⟩, hz⟩ := hsrc
      have hnz : z.val ≠ 0 := by
        intro hz₀
        have hzero : z = zeroDisc := Subtype.ext hz₀
        subst z
        exact hfilled v ⟨L w, hz.trans hx'⟩
      obtain ⟨w', hA', hT'⟩ := hpunctured v z hnz
      have hw : w' = w := hLi (hAi (hA'.symm.trans (hz.trans hx')))
      exact ⟨hs.symm ▸ ⟨_, hz⟩,
        (congrArg e hz.symm).trans ((he (v, z)).trans (hT'.trans
          ((congrArg (MarkedCompactCommonWindowProofs.windowTarget c) hw).trans hy'.symm)))⟩
    · rw [ht] at htgt
      obtain ⟨⟨v, z⟩, hz⟩ := htgt
      have hnz : z.val ≠ 0 := by
        intro hz₀
        have hzero : z = zeroDisc := Subtype.ext hz₀
        subst z
        have hw : y.2 = w.2.val := congrArg Prod.snd ((hcentre v).symm.trans (hz.trans hy'))
        exact w.2.property ⟨j, hj.trans (congrArg (centreCover c).map hw)⟩
      obtain ⟨w', hA', hT'⟩ := hpunctured v z hnz
      have hw : w' = w := hTi (hT'.symm.trans (hz.trans hy'))
      have hpair : A (v, z) = x' := hA'.trans
        ((congrArg (fun q ↦ attach (.inl (L q))) hw).trans hx'.symm)
      exact ⟨hs.symm ▸ ⟨_, hpair⟩, (congrArg e hpair.symm).trans ((he (v, z)).trans hz)⟩
  have hnonzero (v : pathComponent (canonicalPatchParameter c)) (z : PowerDisc.Disc)
      (hz : z.val ≠ 0) : (A (v, z), T (v, z)) ∈ printedCommonWindowGraph h c := by
    obtain ⟨w, hwA, hwT⟩ := hpunctured v z hz
    letI : PathConnectedSpace (pathComponent (canonicalPatchParameter c)) :=
      isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent
    letI : PathConnectedSpace (centreCover c).puncturedSurface :=
      (centreCover c).puncturedSurface_pathConnected w.2
    let p := PathConnectedSpace.somePath (printedWindowAnchor h c) w
    exact ⟨w, p, hwA.trans
      (MarkedCompactCommonWindowProofs.window_endpoint_of_lift hcover h c L hL₀ hL w p).symm, hwT⟩
  refine ⟨e, ⟨?_, ?_, ?_⟩, ht.symm ▸ ⟨(u, zeroDisc), hyT⟩⟩
  · rw [hs]
    rintro _ ⟨q, rfl⟩
    change (baseMap (A q)).1 ∈ printedCommonWindow c
    rw [(hbase q).1]
    exact hparam q.1
  · rw [ht]
    rintro _ ⟨q, rfl⟩
    exact ⟨(hbase q).2.symm ▸ hparam q.1, mem_univ _⟩
  intro x' _ y' _ hstrip
  letI : T2Space Total := compact_total_t2_aux hcover
  constructor
  · exact fun hxy ↦ strip_contains_closure e _ hgraph hxy hstrip
  · rintro ⟨hx', rfl⟩
    rw [hs] at hx'
    obtain ⟨⟨v, z⟩, rfl⟩ := hx'
    rw [he]
    by_cases hz : z.val = 0
    · have hzero : z = zeroDisc := Subtype.ext hz
      subst z
      let F : PowerDisc.Disc → Total × (B × (centreCover c).C) :=
        fun w ↦ (A (v, w), T (v, w))
      have hF : Continuous F :=
        (hA.continuous.comp (continuous_const.prodMk continuous_id)).prodMk
          (hT.continuous.comp (continuous_const.prodMk continuous_id))
      have hsub : F '' {w : PowerDisc.Disc | w.val ≠ 0} ⊆ printedCommonWindowGraph h c := by
        rintro _ ⟨w, hw, rfl⟩
        exact hnonzero v w hw
      exact closure_mono hsub (image_closure_subset_closure_image hF
        ⟨zeroDisc, puncturedDisc_zero_mem_closure, rfl⟩)
    · exact subset_closure (hnonzero v z hz)

theorem printed_common_window_atlas_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (c : boundary_punctured 17) :
    IsOpen (printedCommonWindow c) ∧
      PuncturedProductGraphAtlas (Prod.fst ∘ baseMap) (printedCommonWindow c)
        (printedCommonWindowGraph h c) := by
  classical
  have targetCoverage (y : B × (centreCover c).C)
      (hy : y ∈ printedCommonWindow c ×ˢ (univ : Set (centreCover c).C)) :
      ∃ e : OpenPartialHomeomorph Total (B × (centreCover c).C),
        Good(h, c, e) ∧ y ∈ e.target := by
    by_cases hbranch : (centreCover c).map y.2 ∈ range (centreCover c).branch
    · exact printed_common_window_branch_strip_aux hcover h c y hy.1 hbranch
    · exact printed_common_window_regular_strip_aux hcover h c y hy.1 hbranch
  refine ⟨printedCommonWindow_isOpen c, ?_⟩
  change (∀ x ∈ (Prod.fst ∘ baseMap) ⁻¹' printedCommonWindow c,
    ∃ e : OpenPartialHomeomorph Total (B × (centreCover c).C),
      Good(h, c, e) ∧ x ∈ e.source) ∧ _
  refine ⟨?_, targetCoverage⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := printed_common_window_source_closure_aux hcover h c x hx
  obtain ⟨e, hgood, htarget⟩ := targetCoverage y hy
  exact ⟨e, hgood, ((hgood.2.2 x hx y hy (Or.inr htarget)).mp hxy).1⟩

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
