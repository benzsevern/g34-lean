module

public import HodgeLean.Foundations.Program.G34Native.MarkedInteriorSmoothingProofs

/-! The chart supplies marked fibre indices and the bounded graph coordinates for
the boundary period record. The first implication starts from the ordered smooth branch
configurations in a base-changed chart. The second starts from their fibrewise split
marking, dimension and positivity and supplies pointwise coordinates. Analyticity,
rational marking and the geometric construction of those inputs are deferred. -/

@[expose] public section

noncomputable section
open scoped BigOperators Matrix TensorProduct
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- Select the marked printed covers on the positive interior chart.
Source: G34 v1.5, Lemma 8.2 and §9; `markedPrintedCover_marking`. -/
theorem marked_smoothing_select_indices
    (W : TopologicalSpace.Opens (Fin 17 → ℂ))
    (branch : marked_smoothing_domain W → Fin 20 → OnePoint ℂ)
    (distinct : ∀ t, Function.Injective (branch t)) :
    ∃ s : marked_smoothing_domain W → PrintedCoverIndex,
      ∀ t, (markedPrintedCover (s t)).root = printedMonodromy ∧
        (markedPrintedCover (s t)).branch = branch t :=
  marked_smoothing_select_indices_aux W branch distinct

example
    (W : TopologicalSpace.Opens (Fin 17 → ℂ))
    (branch : marked_smoothing_domain W → Fin 20 → OnePoint ℂ)
    (distinct : ∀ t, Function.Injective (branch t)) :
    ∃ s : marked_smoothing_domain W → PrintedCoverIndex,
      ∀ t, (markedPrintedCover (s t)).root = printedMonodromy ∧
        (markedPrintedCover (s t)).branch = branch t :=
  marked_smoothing_select_indices W branch distinct

example (W : TopologicalSpace.Opens (Fin 17 → ℂ))
    (hW0 : (0 : Fin 17 → ℂ) ∈ W) :
    Nonempty (marked_smoothing_domain W) := by
  obtain ⟨u, hu, _, hpos⟩ :=
    HodgeLean.Foundations.Program.boundary_positive_sequence
      (W : Set (Fin 17 → ℂ)) (W.isOpen.mem_nhds hW0)
  exact ⟨⟨u 0, hu 0, fun j ↦ (hpos 0 j).2⟩⟩

example (b : Fin 20 → OnePoint ℂ) (hb : ¬ Function.Injective b)
    (s : PrintedCoverIndex) :
    (markedPrintedCover s).branch ≠ b := by
  intro heq
  exact hb (heq ▸ (markedPrintedCover s).branch_injective)

/-- Assemble the moving planes' bounded graph entries into one ambient coordinate function.
Source: G34 v1.5, Theorem 6.2; van Geemen, LNM 1594, §§5.7–5.10; `weil_positive_plane_period`. -/
theorem marked_smoothing_graph_period
    (W : TopologicalSpace.Opens (Fin 17 → ℂ)) (s : marked_smoothing_domain W → PrintedCoverIndex)
    (eigenvalue : ℂ)
    (mark : ∀ t, ((Fin 4 → ℂ) × (Fin 4 → ℂ)) ≃ₗ[ℂ]
      (Module.End.eigenspace
        ((markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).W.J.baseChange ℂ) eigenvalue))
    (hdim : ∀ t, Module.finrank ℂ (marked_smoothing_plane (s t) eigenvalue (mark t)) = 4)
    (hpos : ∀ t, ∀ v ∈ marked_smoothing_plane (s t) eigenvalue (mark t), v ≠ 0 →
      ∑ i, Complex.normSq (v.2 i) < ∑ i, Complex.normSq (v.1 i)) :
    ∃ period : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ,
      Set.MapsTo period (marked_smoothing_domain W : Set (Fin 17 → ℂ))
        (wtr_Domain 4 : Set (Fin (4 ^ 2) → ℂ)) ∧
      ∀ t : marked_smoothing_domain W,
        marked_smoothing_plane (s t) eigenvalue (mark t) =
          (Matrix.toLin' (wtr_toMat 4 (period t))).graph :=
  marked_smoothing_graph_period_aux W s eigenvalue mark hdim hpos

example
    (W : TopologicalSpace.Opens (Fin 17 → ℂ)) (s : marked_smoothing_domain W → PrintedCoverIndex)
    (eigenvalue : ℂ)
    (mark : ∀ t, ((Fin 4 → ℂ) × (Fin 4 → ℂ)) ≃ₗ[ℂ]
      (Module.End.eigenspace
        ((markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).W.J.baseChange ℂ) eigenvalue))
    (hdim : ∀ t, Module.finrank ℂ (marked_smoothing_plane (s t) eigenvalue (mark t)) = 4)
    (hpos : ∀ t, ∀ v ∈ marked_smoothing_plane (s t) eigenvalue (mark t), v ≠ 0 →
      ∑ i, Complex.normSq (v.2 i) < ∑ i, Complex.normSq (v.1 i)) :
    ∃ period : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ,
      Set.MapsTo period (marked_smoothing_domain W : Set (Fin 17 → ℂ))
        (wtr_Domain 4 : Set (Fin (4 ^ 2) → ℂ)) ∧
      ∀ t : marked_smoothing_domain W,
        marked_smoothing_plane (s t) eigenvalue (mark t) =
          (Matrix.toLin' (wtr_toMat 4 (period t))).graph :=
  marked_smoothing_graph_period W s eigenvalue mark hdim hpos

example (P : Submodule ℂ ((Fin 4 → ℂ) × (Fin 4 → ℂ)))
    (v : Fin 4 → ℂ) (hv : v ≠ 0) (hmem : (0, v) ∈ P)
    (A : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)) :
    P ≠ A.graph := by
  intro heq
  rw [heq] at hmem
  change v = A 0 at hmem
  exact hv (hmem.trans (map_zero A))

end HodgeLean.Foundations.Program.G34Native
