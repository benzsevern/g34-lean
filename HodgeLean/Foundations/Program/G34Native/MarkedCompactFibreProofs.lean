module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreSplit
public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibrePatchProofs
public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreVertical
public import HodgeLean.Foundations.Program.G34Native.MarkedMovingDiscFill
public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreOrbit

import HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
import HodgeLean.Foundations.Program.G34Native.MarkedCompactTotalHausdorff
import HodgeLean.Foundations.Library.Hurwitz.PathSubgroupCoverProofs
import all HodgeLean.Foundations.Program.G34Native.MarkedCompactPrintedDeckDefs
import all HodgeLean.Foundations.Program.G34Native.MarkedCompactDeckDefs
import HodgeLean.Foundations.Program.HurwitzPrymCovSphere
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromyExactness
import HodgeLean.Foundations.Program.RadialTransportSquare
import HodgeLean.Foundations.Program.HurwitzPrymRexCoverLocal
import Mathlib.Topology.Homotopy.Product

public section

noncomputable section

open scoped unitInterval

open Set Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

open MarkedFullBaseGlobalSheet (centreCover centreInfinity includeCentre sheetSubgroup)
open MarkedFullBaseChart (position)
open MarkedFullBaseCentredChart (CentredParameters)
open MarkedMovingDiscFill (DiscSheets discSheetProjection discModelPoint discModelPoint_projects)

local notation "B" => boundary_punctured 17

theorem extend_vertical_comparison_at_centres_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) (j : Fin 20) :
    (∀ x : (centreCover b).C, (centreCover b).map x = (centreCover b).branch j →
      ∃! y : CompactFibre b, (x, y) ∈ closure (printedFibrePathGraph h b)) ∧
    (∀ y : CompactFibre b, (baseMap y.val).2 = (centreCover b).branch j →
      ∃! x : (centreCover b).C, (x, y) ∈ closure (printedFibrePathGraph h b)) := by
  obtain ⟨hleft, hright⟩ := vertical_centre_graph_exists hcover h b j
  obtain ⟨hleftUnique, hrightUnique⟩ := vertical_centre_graph_single_valued hcover h b j
  constructor
  · intro x hx
    obtain ⟨y, hy⟩ := hleft x hx
    exact ⟨y, hy, fun z hz ↦ hleftUnique x hx z y hz hy⟩
  · intro y hy
    obtain ⟨x, hx⟩ := hright y hy
    exact ⟨x, hx, fun z hz ↦ hrightUnique y hy z x hz hx⟩

theorem printedCompactFibre_graph_homeomorph_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) :
    (∀ x y, (x, y) ∈ closure (printedFibrePathGraph h b) ↔ printedCompactFibreMap h b x = y) ∧
    IsHomeomorph (printedCompactFibreMap h b) := by
  classical
  obtain ⟨hregularLeft, hregularRight⟩ := punctured_fibre_closed_graph_unique hcover h b
  have hleft (x : (centreCover b).C) : ∃! y : CompactFibre b, (x, y) ∈ closure (printedFibrePathGraph h b) := by
    by_cases hx : (centreCover b).map x ∈ Set.range (centreCover b).branch
    · obtain ⟨j, hj⟩ := hx
      exact (extend_vertical_comparison_at_centres_aux hcover h b j).1 x hj.symm
    · exact hregularLeft x hx
  have hright (y : CompactFibre b) : ∃! x : (centreCover b).C, (x, y) ∈ closure (printedFibrePathGraph h b) := by
    by_cases hy : (baseMap y.val).2 ∈ Set.range (centreCover b).branch
    · obtain ⟨j, hj⟩ := hy
      exact (extend_vertical_comparison_at_centres_aux hcover h b j).2 y hj.symm
    · exact hregularRight y hy
  have hmem (x : (centreCover b).C) :
      (x, printedCompactFibreMap h b x) ∈ closure (printedFibrePathGraph h b) := by
    have hex : ∃ y : CompactFibre b, (x, y) ∈ closure (printedFibrePathGraph h b) := (hleft x).exists
    unfold printedCompactFibreMap
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  have hgraph : ∀ x y, (x, y) ∈ closure (printedFibrePathGraph h b) ↔ printedCompactFibreMap h b x = y := by
    intro x y
    obtain ⟨z, _, huniq⟩ := hleft x
    refine ⟨fun hy ↦ (huniq _ (hmem x)).trans (huniq _ hy).symm, ?_⟩
    rintro rfl
    exact hmem x
  letI : T2Space Total := compact_total_t2 hcover
  refine ⟨hgraph, isHomeomorph_iff_continuous_bijective.mpr
    ⟨printed_compact_fibre_continuous_of_graph hcover h b hgraph, ?_, ?_⟩⟩
  · intro x₁ x₂ he
    obtain ⟨z, _, huniq⟩ := hright (printedCompactFibreMap h b x₂)
    exact (huniq _ ((hgraph _ _).mpr he)).trans (huniq _ (hmem x₂)).symm
  · intro y
    obtain ⟨x, hx, _⟩ := hright y
    exact ⟨x, (hgraph _ _).mp hx⟩

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

theorem printedCompactFibre_sphere_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) (x : (centreCover b).C) :
    (baseMap (printedCompactFibreMap h b x).val).2 = (centreCover b).map x := by
  let S : Set ((centreCover b).C × CompactFibre b) :=
    {z | (baseMap z.2.val).2 = (centreCover b).map z.1}
  have hclosed : IsClosed S :=
    isClosed_eq (compact_total_continuous.snd.comp
      (continuous_subtype_val.comp continuous_snd))
      ((centreCover b).holomorphic_map.continuous.comp continuous_fst)
  have hsub : printedFibrePathGraph h b ⊆ S := by
    intro z hz
    obtain ⟨s, p, hx, hy⟩ := hz
    let q := (centreCover b).puncturedMap_isQuotientCoveringMap
    let u := q.isCoveringMap.monodromy p (Classical.choose (h b))
    change (baseMap z.2.val).2 = (centreCover b).map z.1
    rw [hx, hy]
    exact (congrArg Subtype.val
      (show (centreCover b).puncturedMap u.val = s from u.property)).symm
  have hgraph := (printedCompactFibre_graph_homeomorph_aux hcover h b).1
    x (printedCompactFibreMap h b x)
  exact closure_minimal hsub hclosed (hgraph.mpr rfl)

set_option maxHeartbeats 400000 in
theorem printedCompactFibre_deck_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B)
    (g : PrintedReflectionGroup) (x : (centreCover b).C) :
    printedCompactDeck g (printedCompactFibreMap h b x).val =
      (printedCompactFibreMap h b (g • x)).val := by
  let q := (centreCover b).puncturedMap_isQuotientCoveringMap
  let x₀ := Classical.choose (h b)
  let a := infinityPath b
  let k := FundamentalGroup.map
    (includeCentre MarkedFullBaseGlobalSheet.referenceParameter)
    (centreInfinity MarkedFullBaseGlobalSheet.referenceParameter) (printedStaticLoop g)
  obtain ⟨l, hl⟩ := (centreCover b).puncturedMonodromy_surjective (centreInfinity b) x₀
    (MulOpposite.op g)
  have hstart :
      PathSubgroupCover.sheet sheetSubgroup (a.trans (l.toPath.map (includeCentre b))) =
        PathSubgroupCover.sheet sheetSubgroup (k.toPath.trans a) := by
    have he := (Classical.choose_spec (h b) l g).mpr hl
    change attach (.inl (PathSubgroupCover.sheet sheetSubgroup
      (a.trans (l.toPath.map (includeCentre b))))) =
      attach (.inl (PathSubgroupCover.sheet sheetSubgroup (k.toPath.trans a))) at he
    exact Sum.inl_injective (Quotient.exact he : pointLabel (.inl _) = pointLabel (.inl _))
  let deckFibre (y : CompactFibre b) : CompactFibre b :=
    ⟨printedCompactDeck g y.val,
      (congrArg Prod.fst (compactDeck_base k y.val)).trans y.property⟩
  let F : (centreCover b).C × CompactFibre b → (centreCover b).C × CompactFibre b :=
    fun z ↦ (g • z.1, deckFibre z.2)
  have hF : Continuous F :=
    (((centreCover b).holomorphic_action g).continuous.comp continuous_fst).prodMk
      (((printedCompactDeck g).continuous.comp
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  have hsub : printedFibrePathGraph h b ⊆ F ⁻¹' closure (printedFibrePathGraph h b) := by
    intro z hz
    obtain ⟨s, p, hx, hy⟩ := hz
    apply subset_closure
    refine ⟨s, l.toPath.trans p, ?_, ?_⟩
    · change g • z.1 = (q.isCoveringMap.monodromy (l.toPath.trans p) x₀).val.val
      rw [hx, q.isCoveringMap.monodromy_trans_apply]
      have hmono := q.fundamentalGroupToMulOpposite_apply_eq_iff.mp hl
      have he : q.toPermFiber (centreInfinity b) g x₀ =
          q.isCoveringMap.monodromy l.toPath x₀ := Subtype.ext hmono
      rw [← he, q.monodromy_toPermFiber]
      rfl
    · change printedCompactDeck g z.2.val = _
      rw [hy]
      have hmap : (l.toPath.trans p).map (includeCentre b) =
          (l.toPath.map (includeCentre b)).trans (p.map (includeCentre b)) := by
        refine Quotient.inductionOn₂ l.toPath p (fun L P ↦ ?_)
        exact congrArg Path.Homotopic.Quotient.mk
          (Path.map_trans L P (includeCentre b).continuous)
      rw [hmap]
      have he :
          (⟨PathSubgroupCover.sheet sheetSubgroup (a.trans (l.toPath.map (includeCentre b))), rfl⟩ :
            MarkedFullBaseGlobalSheet.projection ⁻¹' {includeCentre b (centreInfinity b)}) =
          ⟨PathSubgroupCover.sheet sheetSubgroup (k.toPath.trans a), rfl⟩ := Subtype.ext hstart
      let t := p.map (includeCentre b)
      let d := l.toPath.map (includeCentre b)
      have hp : PathSubgroupCover.sheet sheetSubgroup ((a.trans d).trans t) =
          PathSubgroupCover.sheet sheetSubgroup ((k.toPath.trans a).trans t) :=
        (PathSubgroupCover.monodromy_sheet sheetSubgroup hcover (a.trans d) t).symm.trans
          ((congrArg (fun y ↦ (hcover.monodromy t y).val) he).trans
            (PathSubgroupCover.monodromy_sheet sheetSubgroup hcover (k.toPath.trans a) t))
      apply congrArg (fun y ↦ attach (.inl y))
      calc
        PathSubgroupCover.sheet sheetSubgroup (k.toPath.trans (a.trans t)) =
            PathSubgroupCover.sheet sheetSubgroup ((k.toPath.trans a).trans t) :=
          congrArg (PathSubgroupCover.sheet sheetSubgroup)
            (Path.Homotopic.Quotient.trans_assoc k.toPath a t).symm
        _ = PathSubgroupCover.sheet sheetSubgroup ((a.trans d).trans t) := hp.symm
        _ = PathSubgroupCover.sheet sheetSubgroup (a.trans (d.trans t)) :=
          congrArg (PathSubgroupCover.sheet sheetSubgroup)
            (Path.Homotopic.Quotient.trans_assoc a d t)
  let y := printedCompactFibreMap h b x
  have hgraph := (printedCompactFibre_graph_homeomorph_aux hcover h b).1
  have hpair : (x, y) ∈ closure (printedFibrePathGraph h b) := (hgraph x y).mpr rfl
  have hm : F (x, y) ∈ closure (printedFibrePathGraph h b) :=
    closure_minimal hsub (isClosed_closure.preimage hF) hpair
  exact congrArg Subtype.val ((hgraph (g • x) (deckFibre y)).mp hm).symm

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

#print axioms HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal.printedCompactFibre_sphere_aux
#print axioms HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal.printedCompactFibre_deck_aux
#print axioms HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal.printedCompactFibre_graph_homeomorph_aux
#print axioms HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal.printed_compact_fibre_continuous_of_graph
