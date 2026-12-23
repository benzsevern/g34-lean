module
-- shake: keep-all

import HodgeLean.Foundations.Program.G34Native.MarkedCompactCommonWindow
import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalTopologyChecks
import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreChart
import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreLocalGraph
import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreOrbit
import HodgeLean.Foundations.Program.BraidBridgesThreeIsotopy
import all HodgeLean.Foundations.Program.G34Native.MarkedCompactTotalChecks
import all HodgeLean.Foundations.Program.G34Native.MarkedCompactTotalProofs
import HodgeLean.Foundations.Program.G34Native.MarkedPuncturedCoverTransport

noncomputable section

open Set Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

open MarkedFullBaseGlobalSheet (centreCover centre_branch includeCentre referenceParameter radius
  powered_positions_separated)
open MarkedFullBaseChart (position)
open MarkedFullBaseCentredChart (centredSphereMove)
open MarkedMovingDiscFill (discSheetProjection movingDiscChart)

local notation "B" => boundary_punctured 17

-- The coordinates, signed sheets, punctured square and endpoint use the same family.
set_option maxHeartbeats 400000 in
example (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (a : Patch) (ha : a.label = 12) (u : pathComponent a.parameter)
    {b₀ b₁ : B} (T : CoverConfigurationTrivialization centreCover b₀) (p : Path b₀ b₁) :
    let F : TopologicalCoverFamily centreCover := printedCommonWindowFamily hcover hmono
    let z₀ : PowerDisc.Disc := ⟨0, by norm_num⟩
    let zPlus : PowerDisc.Disc := ⟨1 / 2, by norm_num [norm_div, Complex.norm_two]⟩
    let zMinus : PowerDisc.Disc := ⟨-(1 / 2), by norm_num [norm_div, Complex.norm_two]⟩
    let x₀ : F.Total := patchMap a (u, z₀)
    let xPlus : F.Total := patchMap a (u, zPlus)
    let xMinus : F.Total := patchMap a (u, zMinus)
    let q := centredSphereMove a.centre u.val
      ((position a.centre 12 + (radius a.centre : ℂ) * (1 / 4) : ℂ) : OnePoint ℂ)
    (F.projection x₀, F.sphere x₀) = (u.val.val, (position u.val.val 12 : OnePoint ℂ)) ∧
    (F.projection xPlus, F.sphere xPlus) = (u.val.val, q) ∧
    (F.projection xMinus, F.sphere xMinus) = (u.val.val, q) ∧ xPlus ≠ xMinus ∧
    (∀ z, (puncturedConfigurationMap F z).val = (F.projection z.val, F.sphere z.val)) ∧
    IsCoveringMap (puncturedConfigurationMap F) ∧
    ∃ Φ : C((centreCover b₀).puncturedSurface, (centreCover b₁).puncturedSurface),
      (∀ (g : PrintedReflectionGroup) z, Φ (g • z) = g • Φ z) ∧
      ∀ z, (centreCover b₁).puncturedMap (Φ z) = T.move b₁ ((centreCover b₀).puncturedMap z) := by
  dsimp only
  let F : TopologicalCoverFamily centreCover := printedCommonWindowFamily hcover hmono
  have hcoords (x : Total) : baseMap x = (F.projection x, F.sphere x) := by
    rfl
  have hF : IsCoveringMap (puncturedConfigurationMap F) :=
    puncturedConfigurationMap_isCoveringMap_of_compact_total F (Homeomorph.refl Total) hcoords hcover
  refine ⟨?_, ?_, ?_, ?_, fun _ ↦ rfl, hF, punctured_cover_maps_of_total_covering F hF T p⟩
  · have hzero := patch_zero_baseMap a u ⟨0, by norm_num⟩ rfl
    rw [ha] at hzero
    exact (hcoords _).symm.trans hzero
  · have hplus := MarkedCompactTotalProofs.baseMap_patchMap a
      (u, (⟨1 / 2, by norm_num [norm_div, Complex.norm_two]⟩ : PowerDisc.Disc))
    change baseMap _ = (u.val.val, centredSphereMove a.centre u.val
      ((position a.centre a.label + (radius a.centre : ℂ) * (1 / 2 : ℂ) ^ 2 : ℂ) : OnePoint ℂ))
      at hplus
    rw [ha, show (1 / 2 : ℂ) ^ 2 = 1 / 4 by norm_num] at hplus
    exact (hcoords _).symm.trans hplus
  · have hminus := MarkedCompactTotalProofs.baseMap_patchMap a
      (u, (⟨-(1 / 2), by norm_num [norm_div, Complex.norm_two]⟩ : PowerDisc.Disc))
    change baseMap _ = (u.val.val, centredSphereMove a.centre u.val
      ((position a.centre a.label + (radius a.centre : ℂ) * (-(1 / 2) : ℂ) ^ 2 : ℂ) : OnePoint ℂ))
      at hminus
    rw [ha, show (-(1 / 2) : ℂ) ^ 2 = 1 / 4 by norm_num] at hminus
    exact (hcoords _).symm.trans hminus
  · intro he
    have hz := congrArg (fun z : pathComponent a.parameter × PowerDisc.Disc ↦ z.2.val)
      (patchMap_injective a he)
    change (1 / 2 : ℂ) = -(1 / 2) at hz
    norm_num at hz

-- Lift the negative endpoint and test both signs against that same printed point.
set_option maxHeartbeats 400000 in
example (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (a : Patch) (ha : a.label = 12)
    (u : pathComponent a.parameter)
    (hu : u.val.val = MarkedFullBaseGlobalSheet.referenceParameter) :
    let b := MarkedFullBaseGlobalSheet.referenceParameter
    let zPlus : PowerDisc.Disc := ⟨1 / 2, by norm_num [norm_div, Complex.norm_two]⟩
    let zMinus : PowerDisc.Disc := ⟨-(1 / 2), by norm_num [norm_div, Complex.norm_two]⟩
    let yPlus := attachedFibreDisc a u hu zPlus
    let yMinus := attachedFibreDisc a u hu zMinus
    let t := MarkedFullBaseCentredChart.centredSphereMove a.centre u.val
      ((MarkedFullBaseChart.position a.centre 12 +
        (MarkedFullBaseGlobalSheet.radius a.centre : ℂ) * (1 / 4) : ℂ) : OnePoint ℂ)
    ∃ x : (centreCover b).C,
      (centreCover b).map x = t ∧
      (baseMap yPlus.val).2 = t ∧ (baseMap yMinus.val).2 = t ∧
      (x, yMinus) ∈ printedFibrePathGraph h b ∧
      (x, yPlus) ∉ printedFibrePathGraph h b := by
  dsimp only
  let plus : PowerDisc.Punctured := ⟨1 / 2, by norm_num [norm_div, Complex.norm_two]⟩
  let minus : PowerDisc.Punctured := ⟨-(1 / 2), by norm_num [norm_div, Complex.norm_two]⟩
  let fill := fun z : PowerDisc.Punctured ↦ (⟨z.val, z.property.2⟩ : PowerDisc.Disc)
  let y := fun z ↦ attachedFibreDisc a u hu (fill z)
  let t := centredSphereMove a.centre u.val
    ((position a.centre 12 + (radius a.centre : ℂ) * (1 / 4) : ℂ) : OnePoint ℂ)
  have hatt (z : PowerDisc.Punctured) : (y z).val = attach (.inl (seam a (u, z))) := by
    apply Quotient.sound
    change pointLabel (.inr ⟨a, u, fill z⟩) = pointLabel (.inl (seam a (u, z)))
    have hz : (fill z).val ≠ 0 := z.property.1
    simp only [pointLabel, dite_eq_right hz] <;> rfl
  have hproj (z : PowerDisc.Punctured) (hz : z.val ^ 2 = (1 / 4 : ℂ)) :
      (baseMap (y z).val).2 = t := by
    have hp := congrArg Prod.snd (MarkedCompactTotalProofs.baseMap_patchMap a (u, fill z))
    change (baseMap (y z).val).2 =
      centredSphereMove a.centre u.val
        ((position a.centre a.label + (radius a.centre : ℂ) * z.val ^ 2 : ℂ) : OnePoint ℂ) at hp
    rw [ha, hz] at hp
    exact hp
  have hmatch (z : PowerDisc.Punctured) (hz : z.val ^ 2 = (1 / 4 : ℂ)) :
      ∃ x, (x, y z) ∈ printedFibrePathGraph h referenceParameter ∧
        (centreCover referenceParameter).map x = t ∧
        (centreCover referenceParameter).map x ∉ range (centreCover referenceParameter).branch := by
    let w := seam a (u, z)
    let q := MarkedFullBaseGlobalSheet.projection w
    have hparam : q.val.1 = referenceParameter :=
      (congrArg (fun v ↦ (baseMap v).1) (hatt z).symm).trans (y z).property
    have hregular : q.val.2 ∉ range (centreCover referenceParameter).branch := by
      rintro ⟨j, hj⟩
      exact q.property ⟨j, by rw [hparam, ← centre_branch]; exact hj⟩
    let s : (centreCover referenceParameter).puncturedBase := ⟨q.val.2, hregular⟩
    obtain ⟨p, hp⟩ := vertical_orbit_exhaustion_aux hcover referenceParameter s w
      (Subtype.ext (Prod.ext hparam rfl))
    let lift := (centreCover referenceParameter).puncturedMap_isQuotientCoveringMap.isCoveringMap.monodromy
      p (Classical.choose (h referenceParameter))
    have hprinted : (centreCover referenceParameter).map lift.val.val = s.val :=
      congrArg Subtype.val (show (centreCover referenceParameter).puncturedMap lift.val = s from lift.property)
    have hseam := (a.comparison (u, z)).val.property
    change q = movingDiscChart a.centre (powered_positions_separated a.centre).1
      (powered_positions_separated a.centre).2 a.parameter a.label
        (discSheetProjection a.sheet (a.comparison (u, z))) at hseam
    rw [a.over_base] at hseam
    have hprintedCoord := congrArg (fun v : MarkedFullBaseDescent.Configuration ↦ v.val.2) hseam
    change s.val = centredSphereMove a.centre u.val
      ((position a.centre a.label + (radius a.centre : ℂ) * z.val ^ 2 : ℂ) : OnePoint ℂ)
      at hprintedCoord
    rw [ha, hz] at hprintedCoord
    refine ⟨lift.val.val, ⟨s, p, rfl, (hatt z).trans (congrArg (fun v ↦ attach (.inl v)) hp.symm)⟩,
      hprinted.trans hprintedCoord, ?_⟩
    rw [hprinted]
    exact s.property
  have hsPlus : plus.val ^ 2 = (1 / 4 : ℂ) := by
    change (1 / 2 : ℂ) ^ 2 = 1 / 4
    norm_num
  have hsMinus : minus.val ^ 2 = (1 / 4 : ℂ) := by
    change (-(1 / 2) : ℂ) ^ 2 = 1 / 4
    norm_num
  have hdistinct : y plus ≠ y minus := by
    intro he
    have hs : seam a (u, plus) = seam a (u, minus) := by
      have hq := (hatt plus).symm.trans ((congrArg Subtype.val he).trans (hatt minus))
      have hl : pointLabel (.inl (seam a (u, plus))) =
          pointLabel (.inl (seam a (u, minus))) := Quotient.exact hq
      exact Sum.inl.inj hl
    have hbase : discSheetProjection a.sheet (a.comparison (u, plus)) =
        discSheetProjection a.sheet (a.comparison (u, minus)) := by
      rw [a.over_base, a.over_base]
      exact Prod.ext rfl (Subtype.ext (hsPlus.trans hsMinus.symm))
    have hc : a.comparison (u, plus) = a.comparison (u, minus) :=
      Subtype.ext (Subtype.ext (Prod.ext hbase hs))
    have hn := congrArg (fun z : pathComponent a.parameter × PowerDisc.Punctured ↦ z.2.val)
      (a.comparison.injective hc)
    change (1 / 2 : ℂ) = -(1 / 2) at hn
    norm_num at hn

  obtain ⟨x, hx, hmap, hregular⟩ := hmatch minus hsMinus
  refine ⟨x, hmap, hproj plus hsPlus, hproj minus hsMinus, hx, ?_⟩
  intro hplus
  obtain ⟨_, _, huniq⟩ := (punctured_fibre_path_graph_unique hcover h referenceParameter).1
    x hregular
  exact hdistinct ((huniq (y plus) hplus).trans (huniq (y minus) hx).symm)

open MarkedCompactFibreSeam (canonicalPatchParameter)
open MarkedFullBaseCentredLift (centredLiftChart)
open MarkedFullBaseGlobalSheet (ComponentChartTotal)

private theorem central_motion (c : B) (w : OnePoint ℂ) :
    centredSphereMove c (canonicalPatchParameter c) w = w := by
  induction w using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change OnePoint.some (b65x_round _ _ _ z) = OnePoint.some z
    have hzero :
        (fun j ↦ position (canonicalPatchParameter c).val j - position c j) =
          (0 : Fin 20 → ℂ) := funext fun j ↦ sub_self (position c j)
    rw [b65x_round, hzero, b65x_pushList_zero]

open Path.Homotopic.Quotient in
set_option maxHeartbeats 400000 in
private theorem vertical_graph_into_window (h : PrintedFibreMonodromyAgreement) (c : B)
    {x : (centreCover c).C} {y : CompactFibre c}
    (hxy : (x, y) ∈ printedFibrePathGraph h c) :
    (y.val, (c, x)) ∈ printedCommonWindowGraph h c := by
  obtain ⟨s, q, hx, hy⟩ := hxy
  let cov := (centreCover c).puncturedMap_isQuotientCoveringMap.isCoveringMap
  let w := Classical.choose (h c)
  let lift := cov.liftPathQuotient q w
  let u : pathComponent (canonicalPatchParameter c) :=
    ⟨canonicalPatchParameter c, Joined.refl _⟩
  let z : ComponentChartTotal c (canonicalPatchParameter c) := (u, (cov.monodromy q w).val)
  obtain ⟨r, hr⟩ := mk_surjective lift
  let p : Path (printedWindowAnchor h c) z := (Path.refl u).prod r
  let f : C((centreCover c).puncturedSurface, (centreCover c).puncturedBase) :=
    ⟨(centreCover c).puncturedMap, cov.continuous⟩
  have hw : f w.val = MarkedFullBaseGlobalSheet.centreInfinity c := w.property
  have hz : f (cov.monodromy q w).val = s := (cov.monodromy q w).property
  have hmap : (mk r).map f = q.cast hw hz := by
    rw [hr]
    exact cov.map_liftPathQuotient q w
  let chart := centredLiftChart c (canonicalPatchParameter c)
  let g : C(ComponentChartTotal c (canonicalPatchParameter c), MarkedFullBaseDescent.Configuration) :=
    ⟨fun v ↦ (chart v).val, continuous_subtype_val.comp chart.continuous⟩
  have hstart : MarkedFullBaseDescent.infinitySection c = g (printedWindowAnchor h c) :=
    Subtype.ext (Prod.ext rfl ((central_motion c _).trans
      (congrArg Subtype.val hw)).symm)
  have hend : g z = includeCentre c s :=
    Subtype.ext (Prod.ext rfl ((central_motion c _).trans
      (congrArg Subtype.val hz)))
  have hpath :
      (p.map g.continuous).cast hstart rfl =
        ((r.map f.continuous).map (includeCentre c).continuous).cast
          (congrArg (includeCentre c) hw).symm
          (hend.trans (congrArg (includeCentre c) hz).symm) := by
    apply Path.ext
    funext t
    exact Subtype.ext (Prod.ext rfl (central_motion c _))
  have hclass : mk ((p.map g.continuous).cast hstart rfl) =
      (q.map (includeCentre c)).cast rfl hend := by
    calc
      _ = mk (((r.map f.continuous).map (includeCentre c).continuous).cast
          (congrArg (includeCentre c) hw).symm
          (hend.trans (congrArg (includeCentre c) hz).symm)) := congrArg mk hpath
      _ = (((mk r).map f).map (includeCentre c)).cast
          (congrArg (includeCentre c) hw).symm
          (hend.trans (congrArg (includeCentre c) hz).symm) := rfl
      _ = ((q.cast hw hz).map (includeCentre c)).cast
          (congrArg (includeCentre c) hw).symm
          (hend.trans (congrArg (includeCentre c) hz).symm) :=
        congrArg (fun d : Path.Homotopic.Quotient (f w.val) (f (cov.monodromy q w).val) ↦
          (d.map (includeCentre c)).cast (congrArg (includeCentre c) hw).symm
            (hend.trans (congrArg (includeCentre c) hz).symm)) hmap
      _ = _ := by
        rw [map_cast]
        exact cast_cast _ _ _ _ _
  have he : printedWindowEndpoint h c z p = y.val := by
    change attach (.inl (PathSubgroupCover.sheet _ ((infinityPath c).trans
      (mk ((p.map g.continuous).cast hstart rfl))))) = y.val
    rw [hclass]
    have hsheet : PathSubgroupCover.sheet MarkedFullBaseGlobalSheet.sheetSubgroup
          ((infinityPath c).trans ((q.map (includeCentre c)).cast rfl hend)) =
        PathSubgroupCover.sheet MarkedFullBaseGlobalSheet.sheetSubgroup
          ((infinityPath c).trans (q.map (includeCentre c))) := by
      have cancel_cast {v v' : MarkedFullBaseDescent.Configuration}
          (hv : v' = v) (d : Path.Homotopic.Quotient
            (MarkedFullBaseDescent.infinitySection c) v) :
          PathSubgroupCover.sheet MarkedFullBaseGlobalSheet.sheetSubgroup
              ((infinityPath c).trans (d.cast rfl hv)) =
            PathSubgroupCover.sheet MarkedFullBaseGlobalSheet.sheetSubgroup
              ((infinityPath c).trans d) := by
        subst v'
        rw [cast_rfl_rfl]
      exact cancel_cast hend (q.map (includeCentre c))
    exact (congrArg (fun w ↦ attach (.inl w)) hsheet).trans hy.symm
  exact ⟨z, p, he.symm, Prod.ext rfl hx⟩

-- The filled label-12 point lies in the common-window closure and outside its regular graph.
set_option maxHeartbeats 400000 in
example (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (a : Patch) (ha : a.label = 12)
    (u : pathComponent a.parameter) (hu : u.val.val = referenceParameter) :
    let y := attachedFibreDisc a u hu ⟨0, by norm_num⟩
    ∃ x, (y.val, (referenceParameter, x)) ∈ closure (printedCommonWindowGraph h referenceParameter) ∧
      (y.val, (referenceParameter, x)) ∉ printedCommonWindowGraph h referenceParameter ∧
      (centreCover referenceParameter).map x = (position referenceParameter 12 : OnePoint ℂ) ∧
      (baseMap y.val).2 = (position referenceParameter 12 : OnePoint ℂ) := by
  dsimp only
  let y := attachedFibreDisc a u hu ⟨0, by norm_num⟩
  obtain ⟨x, hx⟩ := (printedCompactFibre_graph_homeomorph hcover h referenceParameter).2.surjective y
  have hp := congrArg Prod.snd (patch_zero_baseMap a u ⟨0, by norm_num⟩ rfl)
  rw [ha, hu] at hp
  have hs := printedCompactFibre_sphere hcover h referenceParameter x
  rw [hx] at hs
  refine ⟨x, ?_, ?_, hs.symm.trans hp, hp⟩
  · let F : (centreCover referenceParameter).C × CompactFibre referenceParameter →
        Total × (B × (centreCover referenceParameter).C) :=
      fun q ↦ (q.2.val, (referenceParameter, q.1))
    have hF : Continuous F :=
      (continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_const.prodMk continuous_fst)
    have hsub : F '' printedFibrePathGraph h referenceParameter ⊆
        printedCommonWindowGraph h referenceParameter := by
      rintro _ ⟨⟨w, v⟩, hw, rfl⟩
      exact vertical_graph_into_window h referenceParameter hw
    exact closure_mono hsub (image_closure_subset_closure_image hF
      ⟨(x, y), ((printedCompactFibre_graph_homeomorph hcover h referenceParameter).1 x y).mpr hx,
        rfl⟩)
  · rintro ⟨z, _, _, hz⟩
    have hzx : x = z.2.val := congrArg Prod.snd hz
    exact z.2.property ⟨12, (congrFun (centre_branch referenceParameter) 12).trans
      ((hs.symm.trans hp).symm.trans (congrArg (centreCover referenceParameter).map hzx))⟩

private theorem printedWindowPuncturedTransportAudit
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    {b₀ b₁ : B} (T : CoverConfigurationTrivialization centreCover b₀) (p : Path b₀ b₁) :
    ∃ Φ : C((centreCover b₀).puncturedSurface, (centreCover b₁).puncturedSurface),
      (∀ (g : PrintedReflectionGroup) z, Φ (g • z) = g • Φ z) ∧
      ∀ z, (centreCover b₁).puncturedMap (Φ z) = T.move b₁ ((centreCover b₀).puncturedMap z) := by
  let F : TopologicalCoverFamily centreCover := printedCommonWindowFamily hcover hmono
  have hcoords (x : Total) : baseMap x = (F.projection x, F.sphere x) := rfl
  have hF : IsCoveringMap (puncturedConfigurationMap F) :=
    puncturedConfigurationMap_isCoveringMap_of_compact_total F (Homeomorph.refl Total) hcoords hcover
  exact punctured_cover_maps_of_total_covering F hF T p

example (b : B) (hb : b ≠ referenceParameter) :
    (MarkedFullBaseGlobalSheet.projection
      (PathSubgroupCover.sheet MarkedFullBaseGlobalSheet.sheetSubgroup (infinityPath b))).val =
        (b, OnePoint.infty) ∧
    (MarkedFullBaseGlobalSheet.projection
      (PathSubgroupCover.sheet MarkedFullBaseGlobalSheet.sheetSubgroup (infinityPath b))).val.1 ≠
        referenceParameter :=
  ⟨rfl, hb⟩

private def offReferenceParameter : B :=
  ⟨fun j ↦ -referenceParameter.val j, fun j ↦ by
    change 0 < ‖-referenceParameter.val j‖ ∧ ‖-referenceParameter.val j‖ < 1
    rw [norm_neg]
    exact referenceParameter.property j⟩

example :
    (MarkedFullBaseGlobalSheet.projection
      (PathSubgroupCover.sheet MarkedFullBaseGlobalSheet.sheetSubgroup
        (infinityPath offReferenceParameter))).val = (offReferenceParameter, OnePoint.infty) ∧
    offReferenceParameter ≠ referenceParameter := by
  refine ⟨rfl, ?_⟩
  intro heq
  have hcoord := congrArg (fun b : B ↦ b.val 0) heq
  change -referenceParameter.val 0 = referenceParameter.val 0 at hcoord
  have hnorm : 0 < ‖referenceParameter.val 0‖ := (referenceParameter.property 0).1
  exact (norm_pos_iff.mp hnorm) (CharZero.neg_eq_self_iff.mp hcoord)

private theorem printedWindowPuncturedTransportGlobalCoverAudit
    (hmono : PrintedFibreMonodromyAgreement)
    {b₀ b₁ : B} (T : CoverConfigurationTrivialization centreCover b₀) (p : Path b₀ b₁) :
    ∃ Φ : C((centreCover b₀).puncturedSurface, (centreCover b₁).puncturedSurface),
      (∀ (g : PrintedReflectionGroup) z, Φ (g • z) = g • Φ z) ∧
      ∀ z, (centreCover b₁).puncturedMap (Φ z) = T.move b₁ ((centreCover b₀).puncturedMap z) :=
  printedWindowPuncturedTransportAudit
    (hcover := MarkedFullBaseGlobalSheet.global_projection_isCoveringMap) hmono T p

#print axioms printedWindowPuncturedTransportGlobalCoverAudit
#print axioms printedWindowPuncturedTransportAudit
#print axioms printed_common_window_source_closure_aux
#print axioms printed_common_window_regular_strip_aux
#print axioms printed_common_window_branch_strip_aux
#print axioms printed_common_window_atlas_aux
#print axioms printed_common_window_atlas

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
