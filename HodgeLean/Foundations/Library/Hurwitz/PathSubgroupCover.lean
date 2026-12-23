module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hurwitz.PathSubgroupCoverProofs

/-! Implication from local null-homotopy of loops to even covering of the subgroup
path quotient. -/

public section

namespace HodgeLean.Foundations.Library.Hurwitz.PathSubgroupCover

/-- Continuation inside a path-connected component of a loop-null open gives each sheet
its own copy of that component.
Source: Hatcher, Algebraic Topology, §1.3, covering space associated to a subgroup. -/
theorem projection_isCoveringMap {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {o : X} (H : Subgroup (FundamentalGroup X o))
    (hlocal : ∀ x : X, ∃ U : TopologicalSpace.Opens X, ∃ hx : x ∈ U,
      ∀ l : FundamentalGroup U ⟨x, hx⟩,
        FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) ⟨x, hx⟩ l = 1) :
    IsCoveringMap (projection H) :=
  projection_isCoveringMap_aux H hlocal

example {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X] {o : X}
    (hlocal : ∀ x : X, ∃ U : TopologicalSpace.Opens X, ∃ hx : x ∈ U,
      ∀ l : FundamentalGroup U ⟨x, hx⟩,
        FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) ⟨x, hx⟩ l = 1) :
    IsCoveringMap (projection (⊥ : Subgroup (FundamentalGroup X o))) :=
  projection_isCoveringMap ⊥ hlocal

end HodgeLean.Foundations.Library.Hurwitz.PathSubgroupCover
