module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactCommonWindowProofs
public import HodgeLean.Foundations.Library.Topology.PuncturedProductGraph
public import HodgeLean.Foundations.Library.Hurwitz.CoverFamily
public import HodgeLean.Foundations.Program.G34Native.MarkedCompactTotalHausdorff

/-! Implication from named vertical monodromy and the global sheet covering to
the common-window charts on the filled G34 total. -/

public section

noncomputable section

open Set Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library
open HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

open MarkedFullBaseGlobalSheet (centreCover sheetSubgroup)
open MarkedCompactFibreSeam (canonicalPatchParameter)

 /-- The closure of the marked path graph agrees with open product charts at every
 source and target point over the centred parameter component.
 Source: `centred_window_monodromy_transitive`, `centred_sheet_restriction` and
 Forster, Lectures on Riemann Surfaces, §§2 and 4 (local power coordinates). -/
theorem printed_common_window_atlas
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (c : boundary_punctured 17) :
    IsOpen (printedCommonWindow c) ∧
      PuncturedProductGraphAtlas (Prod.fst ∘ baseMap) (printedCommonWindow c)
        (printedCommonWindowGraph h c) :=
  printed_common_window_atlas_aux hcover h c

local notation "B" => boundary_punctured 17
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

set_option maxHeartbeats 400000 in
/-- Every source point over the window has a partner in the relative closure.
Source: the moving filled patches and density of the punctured disc (`puncturedDisc_zero_mem_closure`). -/
theorem printed_common_window_source_closure
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (c : B)
    (x : Total) (hx : x ∈ (Prod.fst ∘ baseMap) ⁻¹' printedCommonWindow c) :
    ∃ y ∈ printedCommonWindow c ×ˢ (univ : Set (centreCover c).C),
      (x, y) ∈ closure (printedCommonWindowGraph h c) :=
  printed_common_window_source_closure_aux hcover h c x hx

set_option maxHeartbeats 400000 in
example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (c : B)
    (x : Total) (hx : x ∈ (Prod.fst ∘ baseMap) ⁻¹' printedCommonWindow c) :
    ∃ y ∈ printedCommonWindow c ×ˢ (univ : Set (centreCover c).C),
      (x, y) ∈ closure (printedCommonWindowGraph h c) :=
  printed_common_window_source_closure hcover h c x hx

set_option maxHeartbeats 400000 in
/-- A regular printed point has a two-sided strip.
Source: `centred_sheet_restriction` and uniqueness of lifted paths (Hatcher, *Algebraic Topology*, §1.3,
Proposition 1.34). -/
theorem printed_common_window_regular_strip
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (c : B)
    (y : B × (centreCover c).C) (hy : y.1 ∈ printedCommonWindow c)
    (hbranch : (centreCover c).map y.2 ∉ range (centreCover c).branch) :
    ∃ e : OpenPartialHomeomorph Total (B × (centreCover c).C),
      Good(h, c, e) ∧ y ∈ e.target :=
  printed_common_window_regular_strip_aux hcover h c y hy hbranch

set_option maxHeartbeats 400000 in
example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (c : B)
    (y : B × (centreCover c).C) (hy : y.1 ∈ printedCommonWindow c)
    (hbranch : (centreCover c).map y.2 ∉ range (centreCover c).branch) :
    ∃ e : OpenPartialHomeomorph Total (B × (centreCover c).C),
      Good(h, c, e) ∧ y ∈ e.target :=
  printed_common_window_regular_strip hcover h c y hy hbranch

set_option maxHeartbeats 400000 in
/-- A printed point over a branch value has a two-sided strip.
Source: Forster, Lectures on Riemann Surfaces, §§2 and 4. -/
theorem printed_common_window_branch_strip
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (c : B)
    (y : B × (centreCover c).C) (hy : y.1 ∈ printedCommonWindow c)
    (hbranch : (centreCover c).map y.2 ∈ range (centreCover c).branch) :
    ∃ e : OpenPartialHomeomorph Total (B × (centreCover c).C),
      Good(h, c, e) ∧ y ∈ e.target :=
  printed_common_window_branch_strip_aux hcover h c y hy hbranch

set_option maxHeartbeats 400000 in
example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (c : B)
    (y : B × (centreCover c).C) (hy : y.1 ∈ printedCommonWindow c)
    (hbranch : (centreCover c).map y.2 ∈ range (centreCover c).branch) :
    ∃ e : OpenPartialHomeomorph Total (B × (centreCover c).C),
      Good(h, c, e) ∧ y ∈ e.target :=
  printed_common_window_branch_strip hcover h c y hy hbranch

/-- Equip the actual filled total with the printed fibre maps and the common-window products.
Source: `printedCompactFibre_graph_homeomorph`, `printedCompactFibre_sphere`,
`printedCompactFibre_deck` and `openPartialHomeomorph_of_punctured_product_graph`. -/
@[expose] def printedCommonWindowFamily
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) : TopologicalCoverFamily centreCover where
  Total := Total
  topology := totalTopology
  hausdorff := compact_total_t2 hcover
  projection := Prod.fst ∘ baseMap
  continuous_projection := compact_total_continuous.fst
  fibre b := IsHomeomorph.homeomorph _ (printedCompactFibre_graph_homeomorph hcover h b).2
  local_product b := by
    let U := printedCommonWindow b
    let R := printedCommonWindowGraph h b
    have hb : b ∈ U := ⟨canonicalPatchParameter b, Joined.refl _, rfl⟩
    let x : Total := attach (.inl (PathSubgroupCover.sheet sheetSubgroup (infinityPath b)))
    have hn : ((Prod.fst ∘ baseMap) ⁻¹' U).Nonempty := ⟨x, hb⟩
    have hbase : ∀ q ∈ R, q.2.1 = (baseMap q.1).1 := by
      rintro q ⟨z, p, hx, hy⟩
      exact (congrArg Prod.fst hy).trans ((congrArg (Prod.fst ∘ baseMap) hx).symm)
    obtain ⟨hU, hcharts⟩ := printed_common_window_atlas hcover h b
    obtain ⟨e, hs, ht, hp, _⟩ := openPartialHomeomorph_of_punctured_product_graph
      (Prod.fst ∘ baseMap) compact_total_continuous.fst U R hn hbase hcharts
    exact ⟨U, e, hU, hb, hs, ht, hp⟩
  sphere := Prod.snd ∘ baseMap
  continuous_sphere := compact_total_continuous.snd
  sphere_fibre b x := printedCompactFibre_sphere hcover h b x
  deck := printedCompactDeck
  deck_fibre g b x := printedCompactFibre_deck hcover h b g x

example (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (x : Total) :
    baseMap x = ((printedCommonWindowFamily hcover h).projection x,
      (printedCommonWindowFamily hcover h).sphere x) := rfl

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
