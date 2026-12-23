module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreSplitProofs

/-! Implication from the marked vertical loop agreement to closure of the comparison
in one fibre. -/

public section

noncomputable section

open Set Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

open MarkedFullBaseGlobalSheet (centreCover)

local notation "B" => boundary_punctured 17

/-- Reach the two kinds of branch points by vertical graph limits.
Source: Forster, Lectures on Riemann Surfaces, §§2 and 4, and the vertical power-disc charts. -/
theorem vertical_centre_graph_exists
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) (j : Fin 20) :
    (∀ x : (centreCover b).C, (centreCover b).map x = (centreCover b).branch j →
      ∃ y : CompactFibre b, (x, y) ∈ closure (printedFibrePathGraph h b)) ∧
    (∀ y : CompactFibre b, (baseMap y.val).2 = (centreCover b).branch j →
      ∃ x : (centreCover b).C, (x, y) ∈ closure (printedFibrePathGraph h b)) :=
  vertical_centre_graph_exists_aux hcover h b j

example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) (j : Fin 20) :
    (∀ x : (centreCover b).C, (centreCover b).map x = (centreCover b).branch j →
      ∃ y : CompactFibre b, (x, y) ∈ closure (printedFibrePathGraph h b)) ∧
    (∀ y : CompactFibre b, (baseMap y.val).2 = (centreCover b).branch j →
      ∃ x : (centreCover b).C, (x, y) ∈ closure (printedFibrePathGraph h b)) :=
  vertical_centre_graph_exists hcover h b j

/-- Two limits at a fixed centre select the same opposite endpoint.
Source: The order-two ramification model and the germ identification in compact_total_overlap. -/
theorem vertical_centre_graph_single_valued
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) (j : Fin 20) :
    (∀ (x : (centreCover b).C), (centreCover b).map x = (centreCover b).branch j →
      ∀ (y₁ y₂ : CompactFibre b), (x, y₁) ∈ closure (printedFibrePathGraph h b) →
        (x, y₂) ∈ closure (printedFibrePathGraph h b) → y₁ = y₂) ∧
    (∀ (y : CompactFibre b), (baseMap y.val).2 = (centreCover b).branch j →
      ∀ (x₁ x₂ : (centreCover b).C), (x₁, y) ∈ closure (printedFibrePathGraph h b) →
        (x₂, y) ∈ closure (printedFibrePathGraph h b) → x₁ = x₂) :=
  vertical_centre_graph_single_valued_aux hcover h b j

example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) (j : Fin 20) :
    (∀ (x : (centreCover b).C), (centreCover b).map x = (centreCover b).branch j →
      ∀ (y₁ y₂ : CompactFibre b), (x, y₁) ∈ closure (printedFibrePathGraph h b) →
        (x, y₂) ∈ closure (printedFibrePathGraph h b) → y₁ = y₂) ∧
    (∀ (y : CompactFibre b), (baseMap y.val).2 = (centreCover b).branch j →
      ∀ (x₁ x₂ : (centreCover b).C), (x₁, y) ∈ closure (printedFibrePathGraph h b) →
        (x₂, y) ∈ closure (printedFibrePathGraph h b) → x₁ = x₂) :=
  vertical_centre_graph_single_valued hcover h b j

/-- Off the branch values the closed graph has the unique partners of the based covering comparison.
Source: Hatcher, Algebraic Topology, §1.3, Proposition 1.37, and the transported vertical orbit. -/
theorem punctured_fibre_closed_graph_unique
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) :
    (∀ x : (centreCover b).C, (centreCover b).map x ∉ Set.range (centreCover b).branch →
      ∃! y : CompactFibre b, (x, y) ∈ closure (printedFibrePathGraph h b)) ∧
    (∀ y : CompactFibre b, (baseMap y.val).2 ∉ Set.range (centreCover b).branch →
      ∃! x : (centreCover b).C, (x, y) ∈ closure (printedFibrePathGraph h b)) :=
  punctured_fibre_closed_graph_unique_aux hcover h b

example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) :
    (∀ x : (centreCover b).C, (centreCover b).map x ∉ Set.range (centreCover b).branch →
      ∃! y : CompactFibre b, (x, y) ∈ closure (printedFibrePathGraph h b)) ∧
    (∀ y : CompactFibre b, (baseMap y.val).2 ∉ Set.range (centreCover b).branch →
      ∃! x : (centreCover b).C, (x, y) ∈ closure (printedFibrePathGraph h b)) :=
  punctured_fibre_closed_graph_unique hcover h b

/-- Read a continuous forward map from the identified graph.
Source: The local covering charts away from the branches and the degree-two charts at the centres. -/
theorem printed_compact_fibre_continuous_of_graph
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B)
    (hgraph : ∀ x y, (x, y) ∈ closure (printedFibrePathGraph h b) ↔ printedCompactFibreMap h b x = y) :
    Continuous (printedCompactFibreMap h b) :=
  printed_compact_fibre_continuous_of_graph_aux hcover h b hgraph

example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B)
    (hgraph : ∀ x y, (x, y) ∈ closure (printedFibrePathGraph h b) ↔ printedCompactFibreMap h b x = y) :
    Continuous (printedCompactFibreMap h b) :=
  printed_compact_fibre_continuous_of_graph hcover h b hgraph

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
