module

public import Mathlib.Topology.Maps.Proper.Basic

/-! # A closed graph over a proper map (G34 HM-WIRE, HC1) -/

public section

open Set

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliHCont

/-- A lift with closed graph over a proper map is continuous.
Source: Mathlib v4.36.0, `Topology/Maps/Proper/Basic.lean`, `IsProperMap.prodMap`
and `IsProperMap.isClosedMap` (checked against source). -/
theorem continuous_of_isClosed_graph_over_proper
    {D X Y : Type*} [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y]
    (p : X → Y) (hp : IsProperMap p) (q : D → Y) (hq : Continuous q)
    (r : D → X) (hr : ∀ d, p (r d) = q d)
    (hgraph : IsClosed {z : D × X | z.2 = r z.1}) :
    Continuous r := by
  refine continuous_iff_isClosed.mpr fun s hs => ?_
  let G : Set (D × X) := (univ ×ˢ s) ∩ {z | z.2 = r z.1}
  have hG : IsClosed G := (isClosed_univ.prod hs).inter hgraph
  have hclosed : IsClosed (Prod.map id p '' G) :=
    (isProperMap_id.prodMap hp).isClosedMap _ hG
  have heq : r ⁻¹' s = (fun d => (d, q d)) ⁻¹' (Prod.map id p '' G) := by
    ext d
    constructor
    · intro hd
      exact ⟨(d, r d), ⟨⟨mem_univ _, hd⟩, rfl⟩, Prod.ext rfl (hr d)⟩
    · rintro ⟨⟨d', x⟩, ⟨⟨_, hx⟩, hxr⟩, he⟩
      have hd : d' = d := congrArg Prod.fst he
      subst d'
      change x = r d at hxr
      change r d ∈ s
      exact hxr ▸ hx
  rw [heq]
  exact hclosed.preimage (continuous_id.prodMk hq)

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliHCont

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuliHCont.continuous_of_isClosed_graph_over_proper
