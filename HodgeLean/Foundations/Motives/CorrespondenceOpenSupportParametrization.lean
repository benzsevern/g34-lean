module

public import Mathlib.Topology.Maps.OpenQuotient

@[expose] public section

/-! # Original ambient neighborhoods of open support parametrizations -/
namespace HodgeLean.Foundations.Motives

/-- An actual open parametrization of a support determines an ambient open
whose intersection with the original support is exactly its prescribed image.
Source: Munkres, Topology, §16, subspace topology. -/
theorem exists_ambient_open_support_parametrization
    {M D : Type} [TopologicalSpace M] [TopologicalSpace D]
    (S : Set M) (i : D → M) (hiS : ∀ d, i d ∈ S)
    (hi : Topology.IsOpenEmbedding (fun d => (⟨i d, hiS d⟩ : S)))
    (U : Set D) (hU : IsOpen U) (x : D) (hx : x ∈ U) :
    ∃ W : Set M, IsOpen W ∧ i x ∈ W ∧ W ∩ S = i '' U := by
  let j : D → S := fun d => ⟨i d, hiS d⟩
  have hO : IsOpen (j '' U) := hi.isOpenMap U hU
  obtain ⟨W, hW, hEq⟩ := isOpen_induced_iff.mp hO
  refine ⟨W, hW, ?_, ?_⟩
  · change j x ∈ Subtype.val ⁻¹' W
    rw [hEq]
    exact ⟨x, hx, rfl⟩
  · ext m
    constructor
    · rintro ⟨hmW, hmS⟩
      have hm : (⟨m, hmS⟩ : S) ∈ j '' U := by
        rw [← hEq]
        exact hmW
      obtain ⟨d, hd, he⟩ := hm
      exact ⟨d, hd, congrArg Subtype.val he⟩
    · rintro ⟨d, hd, rfl⟩
      refine ⟨?_, hiS d⟩
      change j d ∈ Subtype.val ⁻¹' W
      rw [hEq]
      exact ⟨d, hd, rfl⟩

end HodgeLean.Foundations.Motives
