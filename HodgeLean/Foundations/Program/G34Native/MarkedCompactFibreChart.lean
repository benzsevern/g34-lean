module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreChartProofs

import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreLocalGraph
import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreOrbit
import HodgeLean.Foundations.Program.G34Native.MarkedCompactTotalProofs

/-! Implication from marked monodromy agreement to a local chart at a printed centre.
The chart concerns the regular comparison in one fixed fibre. -/

public section

noncomputable section

open Set Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

open MarkedFullBaseGlobalSheet (centreCover)

local notation "B" => boundary_punctured 17

/-- The signed patch match gives a chart with open source in the printed surface
and open target in the marked compact fibre.
Source: `centre_branch_affine_square_coordinate`, `printed_square_disc_match_patch`,
and `patchMap_open`.
Consumer: `vertical_centre_graph_single_valued_aux`. -/
theorem printed_centre_matched_chart
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) (j : Fin 20)
    (x : (centreCover b).C) (hx : (centreCover b).map x = (centreCover b).branch j) :
    ∃ (a : Patch) (u : pathComponent a.parameter) (hu : u.val.val = b)
      (e : OpenPartialHomeomorph (centreCover b).C (CompactFibre b)),
      a.label = j ∧ x ∈ e.source ∧
      e x = attachedFibreDisc a u hu ⟨0, by norm_num⟩ ∧
      ∀ x' ∈ e.source, x' ≠ x →
        (centreCover b).map x' ∉ Set.range (centreCover b).branch ∧
        (x', e x') ∈ printedFibrePathGraph h b :=
  printed_centre_matched_chart_aux hcover h b j x hx

open MarkedFullBaseGlobalSheet (centre_branch includeCentre referenceParameter radius
  powered_positions_separated)
open MarkedFullBaseChart (position)
open MarkedFullBaseCentredChart (centredSphereMove)
open MarkedMovingDiscFill (discSheetProjection movingDiscChart)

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

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
