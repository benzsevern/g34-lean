module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Families.CompactChartTransportProofs

@[expose] public section

/-! Implication from a path in the intersection of two product charts to agreement of their H₁ endpoint maps. -/

noncomputable section
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.Families

/-- A path contained in the overlap gives the same integral H₁ maps from either chart.
Source: Hatcher, Algebraic Topology, §2.1; `TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor`. -/
theorem geometricH1Transport_eq_on_overlap
    {B X F G : Type} [TopologicalSpace B] [TopologicalSpace X]
    [TopologicalSpace F] [CompactSpace F] [TopologicalSpace G] [CompactSpace G]
    {π : X → B} {U V : Set B} (chartU : CompactFamilyChart π U F)
    (chartV : CompactFamilyChart π V G) {b c : ↥(U ∩ V)} (segment : Path b c) :
    chartU.geometricH1Transport ⟨b.val, b.property.1⟩ ⟨c.val, c.property.1⟩ =
      chartV.geometricH1Transport ⟨b.val, b.property.2⟩ ⟨c.val, c.property.2⟩ := geometricH1Transport_eq_on_overlap_aux chartU chartV segment

example
    {B X F G : Type} [TopologicalSpace B] [TopologicalSpace X]
    [TopologicalSpace F] [CompactSpace F] [TopologicalSpace G] [CompactSpace G]
    {π : X → B} {U V : Set B} (chartU : CompactFamilyChart π U F)
    (chartV : CompactFamilyChart π V G) {b c : ↥(U ∩ V)} (segment : Path b c) :
    chartU.geometricH1Transport ⟨b.val, b.property.1⟩ ⟨c.val, c.property.1⟩ =
      chartV.geometricH1Transport ⟨b.val, b.property.2⟩ ⟨c.val, c.property.2⟩ := geometricH1Transport_eq_on_overlap chartU chartV segment

end HodgeLean.Foundations.Library.Families
