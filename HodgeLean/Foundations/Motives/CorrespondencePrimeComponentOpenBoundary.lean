module

public import HodgeLean.Foundations.ChowCorrespondenceRat

@[expose] public section

/-! # A component open gives an ambient algebraic boundary omitting the generic point
-/
noncomputable section
open AlgebraicGeometry TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- A nonempty open in the literal reduced prime component is the complement
of an ambient algebraic boundary inside that prime support. -/
theorem prime_component_open_boundary (Z : Scheme.{0}) (z : Z)
    (U : (cycleComponent Z z).Opens) (hU : (U : Set (cycleComponent Z z)).Nonempty) :
    ∃ B : Closeds Z, (B : Set Z) ⊆ closure ({z} : Set Z) ∧ z ∉ B ∧
      ∀ y : cycleComponent Z z, cycleComponentι Z z y ∉ B ↔ y ∈ U := by
  let i := cycleComponentι Z z
  let B : Closeds Z := ⟨i '' (U : Set (cycleComponent Z z))ᶜ,
    i.isClosedEmbedding.isClosedMap _ U.isOpen.isClosed_compl⟩
  have hgenU : genericPoint (cycleComponent Z z) ∈ U :=
    ((genericPoint_spec (cycleComponent Z z)).mem_open_set_iff U.isOpen).mpr
      (by simpa only [Set.univ_inter] using hU)
  refine ⟨B, ?_, ?_, ?_⟩
  · rintro _ ⟨y, _, rfl⟩
    rw [← range_cycleComponentι Z z]
    exact ⟨y, rfl⟩
  · rintro ⟨y, hy, he⟩
    have he' : i y = i (genericPoint (cycleComponent Z z)) :=
      he.trans (HodgeLean.Adapters.a2r_cycleComponentι_genericPoint Z z).symm
    have hygen := i.isClosedEmbedding.injective he'
    subst y
    exact hy hgenU
  · intro y
    constructor
    · intro hnot
      by_contra hy
      exact hnot ⟨y, hy, rfl⟩
    · intro hy hmem
      rcases hmem with ⟨w, hw, he⟩
      have hwy := i.isClosedEmbedding.injective he
      subst w
      exact hw hy

end HodgeLean.Foundations.Motives
