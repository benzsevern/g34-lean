module

public import HodgeLean.Adapters.NormalConeB4aDefs

@[expose] public section

/-! # Normal-cone specialization helpers
-/

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry AlgebraicTopology.Singular

theorem a3b4a_thom_support {M M' : Type} [TopologicalSpace M] [TopologicalSpace M'] {r r' c : ℕ}
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin c → ℂ)))
    (e' : OpenPartialHomeomorph M' ((Fin r' → ℂ) × (Fin c → ℂ)))
    (S : Set M) (S' : Set M') (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (hS' : ∀ y ∈ e'.source, y ∈ S' ↔ (e' y).2 = 0) (F : C(M, M'))
    (W : Set M) (W' : Set M') (hW : W ⊆ e.source) (hW' : W' ⊆ e'.source)
    (hFW : ∀ y ∈ W, F y ∈ W') (hF : ∀ y ∈ W, (e' (F y)).2 = (e y).2) :
    ∀ y ∈ W, F y ∈ S' → y ∈ S := fun y hy h =>
  (hS y (hW hy)).2 ((hF y hy).symm.trans ((hS' (F y) (hW' (hFW y hy))).1 h))

theorem a3b4a_thomNaturality_of
    {M M' : Type} [TopologicalSpace M] [TopologicalSpace M'] {r r' c : ℕ}
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin c → ℂ)))
    (e' : OpenPartialHomeomorph M' ((Fin r' → ℂ) × (Fin c → ℂ)))
    (S : Set M) (S' : Set M') (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (hS' : ∀ y ∈ e'.source, y ∈ S' ↔ (e' y).2 = 0) (F : C(M, M'))
    (W : Set M) (W' : Set M') (hW : W ⊆ e.source) (hW' : W' ⊆ e'.source)
    (hFW : ∀ y ∈ W, F y ∈ W') (hF : ∀ y ∈ W, (e' (F y)).2 = (e y).2) :
    ∃ h, relativeCohomologyMap ℚ (2 * c) (a3b4a_restrictPairMap F W S W' S' hFW h)
        (chartNormalProjectionCoclass (Fin r' → ℂ) c e' S' hS' W' hW') =
      chartNormalProjectionCoclass (Fin r → ℂ) c e S hS W hW := by
  refine ⟨a3b4a_thom_support e e' S S' hS hS' F W W' hW hW' hFW hF, ?_⟩
  have hcomp : a3b4a_restrictPairMap F W S W' S' hFW
        (a3b4a_thom_support e e' S S' hS hS' F W W' hW hW' hFW hF) ≫
      chartNormalProjectionPair (Fin r' → ℂ) c e' S' hS' W' hW' =
      chartNormalProjectionPair (Fin r → ℂ) c e S hS W hW := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext y
      apply Subtype.ext
      exact hF y.1.1 y.1.2
    · ext y
      exact hF y.1 y.2
  unfold chartNormalProjectionCoclass
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp, hcomp]

end HodgeLean.Adapters
