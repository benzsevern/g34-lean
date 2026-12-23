module

public import HodgeLean.Foundations.Program.G34Native.MarkedInteriorSmoothingDefs
public import HodgeLean.Foundations.Program.WeilPeriod.WeilPositivePlanePeriod

@[expose] public section

noncomputable section
open scoped BigOperators Matrix TensorProduct
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

theorem marked_smoothing_select_indices_aux
    (W : TopologicalSpace.Opens (Fin 17 → ℂ))
    (branch : marked_smoothing_domain W → Fin 20 → OnePoint ℂ)
    (distinct : ∀ t, Function.Injective (branch t)) :
    ∃ s : marked_smoothing_domain W → PrintedCoverIndex,
      ∀ t, (markedPrintedCover (s t)).root = printedMonodromy ∧
        (markedPrintedCover (s t)).branch = branch t := by
  let select (t : marked_smoothing_domain W) : PrintedCoverIndex :=
    { tuple := printedMonodromy
      component := Relation.EqvGen.refl _
      branch := branch t
      distinct := distinct t }
  exact ⟨select, fun t ↦ markedPrintedCover_marking (select t)⟩

theorem marked_smoothing_graph_period_aux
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
          (Matrix.toLin' (wtr_toMat 4 (period t))).graph := by
  classical
  have hpoint (t : marked_smoothing_domain W) :
      ∃ τ : wtr_Domain 4,
        marked_smoothing_plane (s t) eigenvalue (mark t) =
          (Matrix.toLin' (wtr_toMat 4 τ)).graph :=
    weil_positive_plane_period
      (marked_smoothing_plane (s t) eigenvalue (mark t)) (hdim t) (hpos t)
  let coord (t : marked_smoothing_domain W) : wtr_Domain 4 :=
    Classical.choose (hpoint t)
  let period (u : Fin 17 → ℂ) : Fin (4 ^ 2) → ℂ :=
    if hu : u ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)) then
      (coord ⟨u, hu⟩).val
    else 0
  have hperiod (t : marked_smoothing_domain W) : period t = (coord t).val := by
    have ht : t.val ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)) := t.property
    exact dite_eq_left ht (t := fun hu ↦ (coord ⟨t.val, hu⟩).val) (e := fun _ ↦ 0)
  refine ⟨period, ?_, ?_⟩
  · intro u hu
    change period u ∈ (wtr_Domain 4 : Set (Fin (4 ^ 2) → ℂ))
    rw [hperiod ⟨u, hu⟩]
    exact (coord ⟨u, hu⟩).property
  · intro t
    rw [hperiod t]
    exact Classical.choose_spec (hpoint t)

#print axioms marked_smoothing_select_indices_aux
#print axioms marked_smoothing_graph_period_aux

end HodgeLean.Foundations.Program.G34Native
