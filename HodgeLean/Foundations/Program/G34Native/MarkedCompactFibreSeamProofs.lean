module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreSeamDefs

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreRegularLift
import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibrePatchProofs
import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseCentredChartDefs
import HodgeLean.Foundations.Program.RelativeFrameFamilyCovering
import HodgeLean.Foundations.Program.BraidBridgesThreeIsotopy
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromyExactness
import Mathlib.Geometry.Manifold.ChartedSpace

public section

noncomputable section

open Set Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

open MarkedMovingDiscFill MarkedFullBaseCentredChart
open HodgeLean.Papers
open MarkedFullBaseGlobalSheet (centreCover centreInfinity includeCentre radius
  powered_positions_separated sheetSubgroup)

local notation "B" => boundary_punctured 17

namespace MarkedCompactFibreSeam

private theorem punctured_pathConnected : PathConnectedSpace PowerDisc.Punctured := by
  let W := Metric.ball (0 : ℂ) 1 \ {(0 : ℂ)}
  let : PathConnectedSpace W := rf7_puncturedDisc_pathConnected 0 0 1 (by norm_num)
  let g : W → PowerDisc.Punctured := fun z ↦
    ⟨z.val, z.property.2, by
      simpa only [Metric.mem_ball, dist_zero_right] using z.property.1⟩
  have hg : Function.Surjective g := by
    intro z
    exact ⟨⟨z.val, Metric.mem_ball.mpr (by rw [dist_zero_right]; exact z.property.2),
      z.property.1⟩, rfl⟩
  exact hg.pathConnectedSpace (continuous_subtype_val.subtype_mk _)

private theorem pullbackComponentCovering {U X E : Type*}
    [TopologicalSpace U] [TopologicalSpace X] [TopologicalSpace E]
    [LocallyPathConnectedSpace U]
    {f : E → X} (hf : IsCoveringMap f) (m : C(U, X))
    (x : {v : U × E // f v.2 = m v.1}) :
    IsCoveringMap (fun y : pathComponent x ↦ y.val.val.1) := by
  intro u
  obtain ⟨hI, V, huV, hV, _, H, hH⟩ := hf (m u)
  let V' : Set U := m ⁻¹' V
  have huV' : u ∈ V' := huV
  let W := pathComponentIn V' u
  have huW : u ∈ W := mem_pathComponentIn_self huV'
  have hW : IsOpen W := (hV.preimage m.continuous).pathComponentIn u
  letI : PathConnectedSpace W :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_pathComponentIn huV')
  let I := f ⁻¹' {m u}
  letI : DiscreteTopology I := hI
  have hWV : W ⊆ V' := pathComponentIn_subset
  let liftBase : W → V := fun a ↦ ⟨m a.val, hWV a.property⟩
  have hLiftBase : Continuous liftBase := (m.continuous.comp continuous_subtype_val).subtype_mk _
  have hInv (a : V × I) : f (H.symm a).val = a.1.val :=
    (hH (H.symm a)).symm.trans (congrArg (fun z : V × I ↦ z.1.val) (H.apply_symm_apply a))
  let sectionAt : W × I → {v : U × E // f v.2 = m v.1} :=
    fun a ↦ ⟨(a.1.val, (H.symm (liftBase a.1, a.2)).val), hInv _⟩
  have hsection : Continuous sectionAt := by
    exact ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (H.symm.continuous.comp
        ((hLiftBase.comp continuous_fst).prodMk continuous_snd)))).subtype_mk _
  let J := {i : I // sectionAt (⟨u, huW⟩, i) ∈ pathComponent x}
  have hmem (a : W) (i : I) :
      sectionAt (a, i) ∈ pathComponent x ↔ sectionAt (⟨u, huW⟩, i) ∈ pathComponent x := by
    have hp := (PathConnectedSpace.joined a (⟨u, huW⟩ : W)).map
      (hsection.comp (continuous_id.prodMk continuous_const) :
        Continuous (fun v : W ↦ sectionAt (v, i)))
    exact ⟨fun h ↦ h.trans hp, fun h ↦ h.trans hp.symm⟩
  let D := (fun y : pathComponent x ↦ y.val.val.1) ⁻¹' W
  let base : D → W := fun y ↦ ⟨y.val.val.val.1, y.property⟩
  have hbase : Continuous base :=
    (continuous_fst.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _
  let sourceSheet : D → f ⁻¹' V := fun y ↦
    ⟨y.val.val.val.2, by
      change f y.val.val.val.2 ∈ V
      rw [y.val.val.property]
      exact hWV y.property⟩
  have hsource : Continuous sourceSheet :=
    (continuous_snd.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _
  have hpair (y : D) : (liftBase (base y), (H (sourceSheet y)).2) = H (sourceSheet y) := by
    exact Prod.ext (Subtype.ext (y.val.val.property.symm.trans (hH (sourceSheet y)).symm)) rfl
  have hround (y : D) : sectionAt (base y, (H (sourceSheet y)).2) = y.val.val := by
    apply Subtype.ext
    exact Prod.ext rfl (congrArg Subtype.val ((congrArg H.symm (hpair y)).trans (H.symm_apply_apply _)))
  let toChart : D → W × J := fun y ↦
    (base y, ⟨(H (sourceSheet y)).2, (hmem _ _).mp ((hround y).symm ▸ y.val.property)⟩)
  let fromChart : W × J → D := fun a ↦
    ⟨⟨sectionAt (a.1, a.2.val), (hmem _ _).mpr a.2.property⟩, a.1.property⟩
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := J)
    ⟨inferInstance, W, huW, hW, hW.preimage
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)), ?_, ?_⟩
  · exact
      { toFun := toChart
        invFun := fromChart
        left_inv := fun y ↦ Subtype.ext (Subtype.ext (hround y))
        right_inv := fun a ↦ Prod.ext rfl (Subtype.ext (congrArg Prod.snd
          (H.apply_symm_apply (liftBase a.1, a.2.val))))
        continuous_toFun := hbase.prodMk ((continuous_snd.comp
          (H.continuous.comp hsource)).subtype_mk _)
        continuous_invFun := ((hsection.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _).subtype_mk _ }
  · exact fun _ ↦ rfl

private theorem locallyPathConnected_of_localHomeomorph {Y U : Type*}
    [TopologicalSpace Y] [TopologicalSpace U] [LocallyPathConnectedSpace U]
    {q : Y → U} (hq : IsLocalHomeomorph q) : LocallyPathConnectedSpace Y := by
  choose e he _ using hq
  letI : ChartedSpace U Y :=
    { atlas := Set.range e
      chartAt := e
      mem_chart_source := he
      chart_mem_atlas := fun y ↦ ⟨y, rfl⟩ }
  exact ChartedSpace.locallyPathConnectedSpace U Y

/-- Build the centred patch with the given regular sheet at its marked model point.
Source: `moving_disc_sheet_comparison` and `moving_disc_full_loop_range_aux`. -/
theorem patch_through_marked_sheet_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) (j : Fin 20)
    (s : PowerDisc.Punctured) (w : MarkedFullBaseGlobalSheet.Total)
    (hw : MarkedFullBaseGlobalSheet.projection w =
      movingDiscChart b (powered_positions_separated b).1 (powered_positions_separated b).2
        (canonicalPatchParameter b) j (⟨canonicalPatchParameter b, Joined.refl _⟩, s)) :
    ∃ a : Patch, a.centre = b ∧ a.parameter.val = b ∧ a.label = j ∧
      (discModelPoint a.sheet).1.val = a.parameter ∧
      (discModelPoint a.sheet).2.val ^ 2 = s.val ∧
      seam a (discModelPoint a.sheet) = w := by
  let p := canonicalPatchParameter b
  let x : DiscSheets b (powered_positions_separated b).1
      (powered_positions_separated b).2 p j :=
    ⟨((⟨p, Joined.refl p⟩, s), w), hw⟩
  have hposition (k : Fin 20) : Continuous (fun v : B ↦ MarkedFullBaseChart.position v k) :=
    (continuous_apply k).comp MarkedFullBaseReferenceMonodromy.position_continuous
  have hopen : IsOpen {v : B | ∀ k : Fin 20, ‖MarkedFullBaseChart.position v k -
      MarkedFullBaseChart.position b k‖ < radius b} := by
    have hball (k : Fin 20) : IsOpen {v : B |
        ‖MarkedFullBaseChart.position v k - MarkedFullBaseChart.position b k‖ < radius b} :=
      isOpen_lt ((hposition k).sub continuous_const).norm continuous_const
    convert isOpen_iInter_of_finite hball using 1
    ext v
    simp only [mem_iInter, mem_ofPred_eq]
  letI : LocallyPathConnectedSpace B := (boundary_punctured 17).isOpen.locallyPathConnectedSpace
  letI : LocallyPathConnectedSpace (CentredParameters b (radius b)) := hopen.locallyPathConnectedSpace
  letI : LocallyPathConnectedSpace (pathComponent p) := (IsOpen.pathComponent p).locallyPathConnectedSpace
  letI : PathConnectedSpace (pathComponent p) :=
    isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent
  letI : LocallyPathConnectedSpace PowerDisc.Punctured :=
    (isOpen_ne.inter
      (isOpen_lt continuous_norm continuous_const) :
        IsOpen {z : ℂ | z ≠ 0 ∧ ‖z‖ < 1}).locallyPathConnectedSpace
  letI : PathConnectedSpace PowerDisc.Punctured := punctured_pathConnected
  have hc : IsCoveringMap (discSheetProjection x) :=
    pullbackComponentCovering hcover
      (movingDiscChart b (powered_positions_separated b).1 (powered_positions_separated b).2 p j) x
  letI : LocallyPathConnectedSpace (pathComponent x) :=
    locallyPathConnected_of_localHomeomorph hc.isLocalHomeomorph
  obtain ⟨comparison, hbased, hover⟩ :=
    moving_disc_sheet_comparison b (powered_positions_separated b).1
      (powered_positions_separated b).2 p j x hc
      (moving_disc_full_loop_range_aux hcover h b
        (powered_positions_separated b).1 (powered_positions_separated b).2 p j x)
  let patch : Patch := ⟨b, p, j, x, comparison, hbased, hover⟩
  refine ⟨patch, rfl, rfl, rfl, rfl, (PowerDisc.squareRoot s).property, ?_⟩
  change (comparison (discModelPoint x)).val.val.2 = w
  rw [hbased]

#print axioms patch_through_marked_sheet_aux

private theorem centred_move_eq (a : Patch) (u : pathComponent a.parameter)
    (hu : u.val.val = a.centre) (z : ℂ) :
    centredSphereMove a.centre u.val (z : OnePoint ℂ) = (z : OnePoint ℂ) := by
  change OnePoint.some (b65x_round _ _ _ z) = OnePoint.some z
  have hzero :
      (fun j ↦ MarkedFullBaseChart.position u.val.val j - MarkedFullBaseChart.position a.centre j) =
        (0 : Fin 20 → ℂ) := by
    funext j
    exact (congrArg (fun c ↦ MarkedFullBaseChart.position c j -
      MarkedFullBaseChart.position a.centre j) hu).trans (sub_self _)
  rw [b65x_round, hzero, b65x_pushList_zero]

set_option maxHeartbeats 400000 in
/-- A single signed seam match gives the graph relation throughout the punctured disc.
Source: `IsCoveringMap.eq_of_comp_eq` and the based regular lift endpoint formula. -/
theorem printed_signed_seam_graph_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) (j : Fin 20)
    (f : C(PowerDisc.Disc, (centreCover b).C)) (d : C(PowerDisc.Disc, PowerDisc.Disc))
    (hd₀ : d ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩)
    (hf : ∀ z, (centreCover b).map (f z) =
      ((MarkedFullBaseChart.position b j + (radius b : ℂ) * (d z).val ^ 2 : ℂ) : OnePoint ℂ))
    (hr : ∀ z : PowerDisc.Punctured, f (fillCoordinate z) ∈ (centreCover b).puncturedSurface)
    (L : C((centreCover b).puncturedSurface, MarkedFullBaseGlobalSheet.Total))
    (hL₀ : L (Classical.choose (h b)).val = PathSubgroupCover.sheet sheetSubgroup (infinityPath b))
    (hL : MarkedFullBaseGlobalSheet.projection ∘ L = includeCentre b ∘ (centreCover b).puncturedMap)
    (a : Patch) (ha : a.centre = b) (u : pathComponent a.parameter)
    (hu₀ : u.val = a.parameter) (hu : u.val.val = b) (hj : a.label = j)
    (flip : Bool) (hg : ∀ z, z.val ≠ 0 → (signedPatchCoordinate flip d z).val ≠ 0)
    (z₀ : PowerDisc.Punctured)
    (hmatch : seam a (u, puncturedCoordinate (signedPatchCoordinate flip d) hg z₀) =
      L ⟨f (fillCoordinate z₀), hr z₀⟩) :
    (signedPatchCoordinate flip d) ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩ ∧
      ∀ z, z.val ≠ 0 → (signedPatchCoordinate flip d z).val ≠ 0 ∧
        (f z, attachedFibreDisc a u hu (signedPatchCoordinate flip d z)) ∈
          printedFibrePathGraph h b := by
  clear hu₀
  let g := signedPatchCoordinate flip d
  have hzero : g ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩ := by
    cases flip
    · exact hd₀
    · apply Subtype.ext
      change (-1 : ℂ) * (d ⟨0, by norm_num⟩).val = 0
      rw [hd₀, mul_zero]
  have hsquare (z : PowerDisc.Disc) : (g z).val ^ 2 = (d z).val ^ 2 := by
    cases flip
    · rfl
    · change ((-1 : ℂ) * (d z).val) ^ 2 = _
      rw [neg_one_mul, neg_sq]
  let F : PowerDisc.Punctured → (centreCover b).puncturedSurface :=
    fun z ↦ ⟨f (fillCoordinate z), hr z⟩
  let S : PowerDisc.Punctured → MarkedFullBaseGlobalSheet.Total :=
    fun z ↦ seam a (u, puncturedCoordinate g hg z)
  have hfill : Continuous fillCoordinate := continuous_subtype_val.subtype_mk _
  have hF : Continuous F := (f.continuous.comp hfill).subtype_mk _
  have hS : Continuous S := by
    have hp : Continuous (puncturedCoordinate g hg) :=
      (continuous_subtype_val.comp (g.continuous.comp hfill)).subtype_mk _
    exact (continuous_snd.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp a.comparison.continuous))).comp (continuous_const.prodMk hp)
  have hproj : MarkedFullBaseGlobalSheet.projection ∘ S =
      MarkedFullBaseGlobalSheet.projection ∘ (L ∘ F) := by
    funext z
    let q := (u, puncturedCoordinate g hg z)
    change MarkedFullBaseGlobalSheet.projection (seam a q) =
      MarkedFullBaseGlobalSheet.projection (L (F z))
    have hq := (a.comparison q).val.property
    change MarkedFullBaseGlobalSheet.projection (seam a q) =
      movingDiscChart a.centre (powered_positions_separated a.centre).1
        (powered_positions_separated a.centre).2 a.parameter a.label
        (discSheetProjection a.sheet (a.comparison q)) at hq
    have hlift : MarkedFullBaseGlobalSheet.projection (L (F z)) =
        includeCentre b ((centreCover b).puncturedMap (F z)) := congrFun hL (F z)
    rw [hq, a.over_base q, hlift]
    apply Subtype.ext
    refine Prod.ext hu ?_
    change centredSphereMove a.centre u.val
      ((MarkedFullBaseChart.position a.centre a.label +
        (radius a.centre : ℂ) * (g (fillCoordinate z)).val ^ 2 : ℂ) : OnePoint ℂ) =
      (centreCover b).map (f (fillCoordinate z))
    rw [centred_move_eq a u (hu.trans ha.symm), ha, hj, hsquare, hf]
  let : PathConnectedSpace PowerDisc.Punctured := punctured_pathConnected
  have he := hcover.eq_of_comp_eq hS (L.continuous.comp hF) hproj z₀ hmatch
  refine ⟨hzero, fun z hz ↦ ⟨hg z hz, ?_⟩⟩
  let t : PowerDisc.Punctured := ⟨z.val, hz, z.property⟩
  apply MarkedCompactFibreLocalGraphProofs.based_regular_lift_graph hcover h b L hL₀ hL
    (F t) (attachedFibreDisc a u hu (g z))
  change patchMap a (u, g z) = attach (.inl (L (F t)))
  calc
    _ = attach (.inl (S t)) := by
      apply Quotient.sound
      change pointLabel (.inr ⟨a, u, g z⟩) = pointLabel (.inl (S t))
      simp only [pointLabel]
      split
      · rename_i hgz
        exact (hg z hz hgz).elim
      · rfl
    _ = _ := congrArg (fun w ↦ attach (.inl w)) (congrFun he t)

#print axioms printed_signed_seam_graph_aux

end MarkedCompactFibreSeam
end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
