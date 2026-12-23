module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactTotalCovering

import HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
import all HodgeLean.Foundations.Program.G34Native.MarkedCompactTotalProofs
import HodgeLean.Foundations.Program.G34Native.MarkedMovingDiscFill
import HodgeLean.Foundations.Program.G34Native.MarkedPuncturedCoverTransport
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseCentredChartChecks

noncomputable section

open Filter Set Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

-- Checks the designated global sheet is on the seam.
example (a : Patch) : seam a (MarkedMovingDiscFill.discModelPoint a.sheet) = a.sheet.val.2 := by
  unfold seam
  rw [a.based]

-- Checks that every vertical germ carries the image of its own parameter slice.
example (a : Patch) (b : pathComponent a.parameter) :
    Set.range (fun z : PowerDisc.Punctured ↦ seam a (b, z)) ∈ verticalGerm a b := by
  apply Filter.mem_map.mpr
  have hu : (Set.univ : Set PowerDisc.Punctured) ∈
      Filter.comap (fun z : PowerDisc.Punctured ↦ z.val) (𝓝 (0 : ℂ)) := Filter.univ_mem
  exact Filter.mem_of_superset hu (fun z _ ↦ ⟨z, rfl⟩)

-- A centre germ contains sheets and distinguishes disjoint vertical seam images.
example (a b : Patch) (u : pathComponent a.parameter) (v : pathComponent b.parameter)
    (hd : Disjoint (Set.range fun z : PowerDisc.Punctured ↦ seam a (u, z))
      (Set.range fun z : PowerDisc.Punctured ↦ seam b (v, z))) :
    (verticalGerm a u).NeBot ∧ verticalGerm a u ≠ verticalGerm b v := by
  letI := puncturedZero_neBot
  haveI : (verticalGerm a u).NeBot := Filter.map_neBot
  refine ⟨inferInstance, fun he ↦ ?_⟩
  have hr (c : Patch) (w : pathComponent c.parameter) :
      Set.range (fun z : PowerDisc.Punctured ↦ seam c (w, z)) ∈ verticalGerm c w :=
    Filter.mem_map.mpr (Filter.mem_of_superset Filter.univ_mem (fun z _ ↦ ⟨z, rfl⟩))
  obtain ⟨x, hx, hy⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (hr a u) (he.symm ▸ hr b v))
  exact Set.disjoint_left.mp hd hx hy

-- Direct check of the quotient's equality relation.
example (x y : MarkedFullBaseGlobalSheet.Total ⊕
    (Σ a : Patch, pathComponent a.parameter × PowerDisc.Disc)) :
    (attach x : Total) = attach y ↔ pointLabel x = pointLabel y :=
  ⟨fun h ↦ Quotient.exact h, fun h ↦ Quotient.sound h⟩

-- Checks the filled centre carries the parameter, labelled branch and germ.
example (a : Patch) (b : pathComponent a.parameter) :
    pointLabel (.inr ⟨a, b, (⟨0, by norm_num⟩ : PowerDisc.Disc)⟩) =
      .inr (b.val.val, a.label, verticalGerm a b) := by
  simp [pointLabel]

-- Checks the global summand lands in the total and retains both coordinates.
example (x : MarkedFullBaseGlobalSheet.Total) :
    let y : Total := attach (.inl x)
    baseMap y = (MarkedFullBaseGlobalSheet.projection x).val := rfl

-- Checks the quotient topology makes the attachment continuous.
public theorem attachment_continuous_for_total_topology :
    @Continuous _ _ inferInstance totalTopology attach := continuous_coinduced_rng

-- Checks that a nonzero coordinate on the filled summand attaches to the global sheet.
example (a : Patch) (b : pathComponent a.parameter) (z : PowerDisc.Punctured) :
    patchMap a (b, ⟨z.val, z.property.2⟩) =
      attach (.inl (seam a (b, z))) :=
  patch_punctured_attachment a (b, z)

section

open MarkedFullBaseCentredChart MarkedMovingDiscFill
open MarkedFullBaseGlobalSheet (radius powered_positions_separated)

open MarkedFullBaseChart (position)

private def halfDisc : PowerDisc.Punctured :=
  ⟨(1 / 2 : ℂ), by norm_num, by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num⟩

-- At half-radius both representatives give the same transported quarter-radius offset.
example (a : Patch) (b : pathComponent a.parameter) :
    let q := (b.val.val, centredSphereMove a.centre b.val
      ((position a.centre a.label + (radius a.centre : ℂ) * (1 / 4) : ℂ) : OnePoint ℂ))
    baseMap (patchMap a (b, ⟨halfDisc.val, halfDisc.property.2⟩)) = q ∧
      baseMap (attach (.inl (seam a (b, halfDisc)))) = q := by
  dsimp only
  have hattach : patchMap a (b, ⟨halfDisc.val, halfDisc.property.2⟩) =
      attach (.inl (seam a (b, halfDisc))) :=
    patch_punctured_attachment a (b, halfDisc)
  have hcoord := MarkedCompactTotalProofs.baseMap_patchMap a
    (b, ⟨halfDisc.val, halfDisc.property.2⟩)
  change baseMap (patchMap a (b, ⟨halfDisc.val, halfDisc.property.2⟩)) =
    (b.val.val, centredSphereMove a.centre b.val
      ((position a.centre a.label + (radius a.centre : ℂ) * (1 / 2 : ℂ) ^ 2 : ℂ) :
        OnePoint ℂ)) at hcoord
  rw [show (1 / 2 : ℂ) ^ 2 = 1 / 4 by norm_num] at hcoord
  exact ⟨hcoord, (congrArg baseMap hattach).symm.trans hcoord⟩

-- Use the two rational sample parameters and label 17 from the centred-chart checks.
example (a : Patch) (b : pathComponent a.parameter)
    (hc : a.centre = MarkedFullBaseCentredChart.sampleCentre)
    (hb : b.val.val = MarkedFullBaseCentredChart.sampleMoving)
    (hj : a.label = (17 : Fin 20)) :
    (baseMap (patchMap a (b, ⟨0, by norm_num⟩))).2 =
      OnePoint.some ((MarkedFullBaseCentredChart.P MarkedFullBaseCentredChart.tMoving : ℝ) : ℂ) ∧
    (baseMap (patchMap a (b, ⟨0, by norm_num⟩))).2 ≠
      (position a.centre a.label : OnePoint ℂ) := by
  have hmove := MarkedFullBaseCentredChart.sampleLabel MarkedFullBaseCentredChart.tMoving
    MarkedFullBaseCentredChart.tMoving_pos MarkedFullBaseCentredChart.tMoving_lt_one
  have hcentre := MarkedFullBaseCentredChart.sampleLabel MarkedFullBaseCentredChart.tCentre
    MarkedFullBaseCentredChart.tCentre_pos MarkedFullBaseCentredChart.tCentre_lt_one
  have hzero := congrArg Prod.snd (patch_zero_baseMap a b ⟨0, by norm_num⟩ rfl)
  change (baseMap (patchMap a (b, ⟨0, by norm_num⟩))).2 =
    (position b.val.val a.label : OnePoint ℂ) at hzero
  have hleft : (position b.val.val a.label : OnePoint ℂ) =
      OnePoint.some ((MarkedFullBaseCentredChart.P MarkedFullBaseCentredChart.tMoving : ℝ) : ℂ) := by
    rw [hb, hj]
    exact congrArg OnePoint.some hmove
  have hright : (position a.centre a.label : OnePoint ℂ) =
      OnePoint.some ((MarkedFullBaseCentredChart.P MarkedFullBaseCentredChart.tCentre : ℝ) : ℂ) := by
    rw [hc, hj]
    exact congrArg OnePoint.some hcentre
  refine ⟨hzero.trans hleft, fun h ↦ ?_⟩
  have he := OnePoint.coe_injective (hleft.symm.trans (hzero.symm.trans (h.trans hright)))
  have hne : MarkedFullBaseCentredChart.P MarkedFullBaseCentredChart.tMoving ≠
      MarkedFullBaseCentredChart.P MarkedFullBaseCentredChart.tCentre := by decide +kernel
  exact hne (by exact_mod_cast he)

#print axioms compact_total_continuous
#print axioms compact_total_overlap
#print axioms MarkedCompactTotalProofs.baseMap_patchMap

-- Checks that unit 1 puts its based comparison into the index type of the attachment.
example (c : boundary_punctured 17) (b : CentredParameters c (radius c)) (j : Fin 20)
    (x : DiscSheets c (powered_positions_separated c).1 (powered_positions_separated c).2 b j)
    [LocallyPathConnectedSpace (pathComponent x)]
    [PathConnectedSpace (pathComponent b × PowerDisc.Punctured)]
    [LocallyPathConnectedSpace (pathComponent b × PowerDisc.Punctured)]
    (hcover : IsCoveringMap (discSheetProjection x))
    (hloops : (FundamentalGroup.mapOfEq (discSheetProjection x) (discModelPoint_projects x)).range =
      (FundamentalGroup.map (PowerDisc.puncturedProjection _ (k := 2) (by decide))
        (discModelPoint x)).range) :
    ∃ a : Patch, a.centre = c ∧ a.label = j := by
  obtain ⟨e, he, hp⟩ :=
    moving_disc_sheet_comparison c (powered_positions_separated c).1
      (powered_positions_separated c).2 b j x hcover hloops
  exact ⟨⟨c, b, j, x, e, he, hp⟩, rfl, rfl⟩

end

-- Checks the two implications at the literal family binder, with the quotient identified
-- with that family's total. The punctured covering comes from the global sheet space.
example
    {b₀ b₁ : boundary_punctured 17}
    (F : TopologicalCoverFamily MarkedFullBaseGlobalSheet.centreCover)
    (T : CoverConfigurationTrivialization MarkedFullBaseGlobalSheet.centreCover b₀)
    (p : Path b₀ b₁)
    (i : Total ≃ₜ F.Total)
    (hi : ∀ x, baseMap x = (F.projection (i x), F.sphere (i x)))
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection) (a b : Patch) :
    Continuous (fun x : Total ↦ (F.projection (i x), F.sphere (i x))) ∧
    (∃ e : OpenPartialHomeomorph (pathComponent a.parameter × PowerDisc.Disc)
        (pathComponent b.parameter × PowerDisc.Disc),
      ∀ x y, (x ∈ e.source ∧ e x = y) ↔ i (patchMap a x) = i (patchMap b y)) ∧
    (∃ Φ : C((MarkedFullBaseGlobalSheet.centreCover b₀).puncturedSurface,
        (MarkedFullBaseGlobalSheet.centreCover b₁).puncturedSurface),
      (∀ (g : PrintedReflectionGroup) w, Φ (g • w) = g • Φ w) ∧
      ∀ w, (MarkedFullBaseGlobalSheet.centreCover b₁).puncturedMap (Φ w) =
        T.move b₁ ((MarkedFullBaseGlobalSheet.centreCover b₀).puncturedMap w)) := by
  have hF := puncturedConfigurationMap_isCoveringMap_of_compact_total F i hi hcover
  refine ⟨?_, ?_, punctured_cover_maps_of_total_covering F hF T p⟩
  · rw [← funext hi]
    exact compact_total_continuous
  · obtain ⟨e, _, _, he⟩ := compact_total_overlap hcover a b
    refine ⟨e, fun x y ↦ (he x y).trans ⟨?_, ?_⟩⟩
    · intro hxy
      exact congrArg (fun z : Total ↦ i z) hxy
    · intro hxy
      exact i.injective hxy

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
