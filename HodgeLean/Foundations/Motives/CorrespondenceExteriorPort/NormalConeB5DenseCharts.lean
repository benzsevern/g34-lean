module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5DenseNormalization
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5Comparison

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace HodgeLean.RealDefs

theorem a3b5_isCycleClass_of_dense_charts {Z : Scheme.{0}}
    (q : Z ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (γ : AlgebraicCycle Z ℚ) (c : ℕ) (A : Set (a3b4_an q))
    (hAS : A ⊆ a3b4_cycleSupport q γ) (hSA : a3b4_cycleSupport q γ ⊆ closure A)
    (hm : ∀ x ∈ a3b4_cycleSupport q γ, a3b4_multiplicity q γ x = 1)
    (β : RelativeCohomology ℚ
      (TopPair.ofSubset (X := a3b4_an q) (a3b4_cycleSupport q γ)ᶜ) (2 * c))
    (hcompare : ∀ (r s : ℕ)
      (e : OpenPartialHomeomorph (a3b4_an q) ((Fin r → ℂ) × (Fin c → ℂ)))
      (f : OpenPartialHomeomorph (a3b4_an q) ((Fin s → ℂ) × (Fin c → ℂ)))
      (he : ∀ y ∈ e.source, y ∈ a3b4_cycleSupport q γ ↔ (e y).2 = 0)
      (hf : ∀ y ∈ f.source, y ∈ a3b4_cycleSupport q γ ↔ (f y).2 = 0),
      a3b4_IsHolChart q e → a3b4_IsHolChart q f →
      ∀ x ∈ e.source, x ∈ f.source →
      ∃ (W : Set (a3b4_an q)) (hW : W ⊆ e.source) (hW' : W ⊆ f.source),
        IsOpen W ∧ x ∈ W ∧
          chartNormalProjectionCoclass (Fin r → ℂ) c e (a3b4_cycleSupport q γ) he W hW =
          chartNormalProjectionCoclass (Fin s → ℂ) c f (a3b4_cycleSupport q γ) hf W hW')
    (hloc : ∀ x ∈ A, ∃ (r : ℕ)
      (e : OpenPartialHomeomorph (a3b4_an q) ((Fin r → ℂ) × (Fin c → ℂ)))
      (he : ∀ y ∈ e.source, y ∈ a3b4_cycleSupport q γ ↔ (e y).2 = 0),
      a3b4_IsHolChart q e ∧ ∃ (U : Set (a3b4_an q)) (hU : U ⊆ e.source),
        IsOpen U ∧ x ∈ U ∧
          relativeCohomologyMap ℚ (2 * c) (a3b4_neighborhoodPairMap U (a3b4_cycleSupport q γ)) β =
          chartNormalProjectionCoclass (Fin r → ℂ) c e (a3b4_cycleSupport q γ) he U hU) :
    a3b4_IsCycleClass q γ c β := by
  apply a3b5_isCycleClass_of_dense_normalization q γ c A hAS hSA hm β
  intro r e he hhol x hx
  obtain ⟨s, f, hf, hfhol, U, hU, hUo, hxU, hβ⟩ := hloc x hx.1
  obtain ⟨V, hVe, hVf, hVo, hxV, hV⟩ :=
    hcompare r s e f he hf hhol hfhol x hx.2 (hU hxU)
  let W := V ∩ U
  have hWV : W ⊆ V := Set.inter_subset_left
  have hWU : W ⊆ U := Set.inter_subset_right
  refine ⟨W, hWV.trans hVe, hVo.inter hUo, ⟨hxV, hxU⟩, ?_⟩
  have h₁ := congrArg (relativeCohomologyMap ℚ (2 * c)
    (neighborhoodSupportInclusionPairMap hWU (a3b4_cycleSupport q γ))) hβ
  rw [chartNormalProjectionCoclass_restrict, ← LinearMap.comp_apply,
    ← relativeCohomologyMap_comp] at h₁
  have h₂ := congrArg (relativeCohomologyMap ℚ (2 * c)
    (neighborhoodSupportInclusionPairMap hWV (a3b4_cycleSupport q γ))) hV
  rw [chartNormalProjectionCoclass_restrict, chartNormalProjectionCoclass_restrict] at h₂
  exact h₁.trans h₂.symm

#print axioms a3b5_isCycleClass_of_dense_charts
end HodgeLean.Adapters
