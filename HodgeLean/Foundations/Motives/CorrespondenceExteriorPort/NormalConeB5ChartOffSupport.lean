module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5Defs
public import HodgeConjecture.Lemmas.AlgebraicTopology.Support.RelativeCohomologySheaf

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular

theorem a3b5_chartCoclass_eq_off_support
    {M E E' : Type} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (c : ℕ)
    (e : OpenPartialHomeomorph M (E × (Fin c → ℂ)))
    (e' : OpenPartialHomeomorph M (E' × (Fin c → ℂ)))
    (S : Set M) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (hS' : ∀ y ∈ e'.source, y ∈ S ↔ (e' y).2 = 0)
    (x : M) (hx : x ∈ e.source) (hx' : x ∈ e'.source) (hxS : x ∉ S) :
    ∃ (W : Set M) (hW : W ⊆ e.source) (hW' : W ⊆ e'.source),
      IsOpen W ∧ x ∈ W ∧ chartNormalProjectionCoclass E c e S hS W hW =
        chartNormalProjectionCoclass E' c e' S hS' W hW' := by
  let O : Set M := e.source ∩ e ⁻¹' {v | v.2 ≠ 0}
  have hO : IsOpen O := e.isOpen_inter_preimage
    (isClosed_singleton.isOpen_compl.preimage continuous_snd)
  let W := O ∩ e'.source
  have haway : ∀ y ∈ W, y ∉ S := fun y hy hyS => hy.1.2 ((hS y hy.1.1).mp hyS)
  letI := neighborhoodSupportRelativeCohomology_subsingleton (TopCat.of M) S (2 * c) W haway
  exact ⟨W, fun _ h => h.1.1, fun _ h => h.2, hO.inter e'.open_source,
    ⟨⟨hx, fun hz => hxS ((hS x hx).mpr hz)⟩, hx'⟩, Subsingleton.elim _ _⟩

#print axioms a3b5_chartCoclass_eq_off_support
end HodgeLean.Adapters
