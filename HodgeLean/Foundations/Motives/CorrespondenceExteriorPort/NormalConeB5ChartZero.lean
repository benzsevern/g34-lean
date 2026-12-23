module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ChartOffSupport

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular

theorem a3b5_chartCoclass_eq_zero
    {M E E' : Type} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (e : OpenPartialHomeomorph M (E × (Fin 0 → ℂ)))
    (e' : OpenPartialHomeomorph M (E' × (Fin 0 → ℂ)))
    (S : Set M) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (hS' : ∀ y ∈ e'.source, y ∈ S ↔ (e' y).2 = 0)
    (W : Set M) (hW : W ⊆ e.source) (hW' : W ⊆ e'.source) :
    chartNormalProjectionCoclass E 0 e S hS W hW =
      chartNormalProjectionCoclass E' 0 e' S hS' W hW' := by
  have hp : chartNormalProjectionPair E 0 e S hS W hW =
      chartNormalProjectionPair E' 0 e' S hS' W hW' := by
    ext w
    · change (⟨(e w.1.1).2, _⟩ : {v : Fin 0 → ℂ // v ≠ 0}) = ⟨(e' w.1.1).2, _⟩
      apply Subtype.ext
      exact Subsingleton.elim _ _
    · change (e w.1).2 = (e' w.1).2
      exact Subsingleton.elim _ _
  unfold chartNormalProjectionCoclass
  rw [hp]

#print axioms a3b5_chartCoclass_eq_zero
end HodgeLean.Adapters
