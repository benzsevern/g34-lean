module
-- shake: keep-all

public import Mathlib.Topology.OpenPartialHomeomorph.Continuity

@[expose] public section

open Set Topology

namespace HodgeLean.Foundations.Library

/-- Two-sided chart coverage of the closure of a punctured product graph.
On each chart strip the closure agrees with the chart graph, including at the filled points.
Source: Forster, Lectures on Riemann Surfaces, §§2 and 4 (local power coordinates and extension).
-/
def PuncturedProductGraphAtlas {X B C : Type*}
    [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace C]
    (p : X → B) (U : Set B) (R : Set (X × (B × C))) : Prop :=
  let Good := fun e : OpenPartialHomeomorph X (B × C) ↦
    e.source ⊆ p ⁻¹' U ∧ e.target ⊆ U ×ˢ (univ : Set C) ∧
      ∀ x ∈ p ⁻¹' U, ∀ y ∈ U ×ˢ (univ : Set C),
        (x ∈ e.source ∨ y ∈ e.target) →
          ((x, y) ∈ closure R ↔ x ∈ e.source ∧ e x = y)
  (∀ x ∈ p ⁻¹' U, ∃ e, Good e ∧ x ∈ e.source) ∧
    ∀ y ∈ U ×ˢ (univ : Set C), ∃ e, Good e ∧ y ∈ e.target

example {X B C : Type*} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace C]
    (p : X → B) (U : Set B) (R : Set (X × (B × C)))
    (h : PuncturedProductGraphAtlas p U R) {x : X} (hx : x ∈ p ⁻¹' U) :
    ∃ e : OpenPartialHomeomorph X (B × C), x ∈ e.source :=
  let ⟨e, _, he⟩ := h.1 x hx
  ⟨e, he⟩

end HodgeLean.Foundations.Library
