module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5DenseDetection

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace

theorem a3b5_isCycleClass_of_dense_normalization {Z : Scheme.{0}}
    (q : Z ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (γ : AlgebraicCycle Z ℚ) (c : ℕ) (A : Set (a3b4_an q))
    (hAS : A ⊆ a3b4_cycleSupport q γ) (hSA : a3b4_cycleSupport q γ ⊆ closure A)
    (hm : ∀ x ∈ a3b4_cycleSupport q γ, a3b4_multiplicity q γ x = 1)
    (β : RelativeCohomology ℚ
      (TopPair.ofSubset (X := a3b4_an q) (a3b4_cycleSupport q γ)ᶜ) (2 * c))
    (hloc : ∀ (r : ℕ)
      (e : OpenPartialHomeomorph (a3b4_an q) ((Fin r → ℂ) × (Fin c → ℂ)))
      (hS : ∀ y ∈ e.source, y ∈ a3b4_cycleSupport q γ ↔ (e y).2 = 0),
      a3b4_IsHolChart q e → ∀ b ∈ A ∩ e.source,
      ∃ (W : Set (a3b4_an q)) (hW : W ⊆ e.source), IsOpen W ∧ b ∈ W ∧
        relativeCohomologyMap ℚ (2 * c) (a3b4_neighborhoodPairMap W (a3b4_cycleSupport q γ)) β =
          chartNormalProjectionCoclass (Fin r → ℂ) c e (a3b4_cycleSupport q γ) hS W hW) :
    a3b4_IsCycleClass q γ c β := by
  intro r e hS x hx hxS hhol
  let S := a3b4_cycleSupport q γ
  let N := flattenedSupportNeighborhood (Fin r → ℂ) c e x hx
  have hN : (N : Set (a3b4_an q)) ⊆ e.source :=
    flattenedSupportNeighborhood_subset_source _ c e x hx
  refine ⟨N, hN, N.isOpen, mem_flattenedSupportNeighborhood _ c e x hx, ?_⟩
  rw [hm x hxS, one_smul]
  have hd := a3b5_restrict_eq_of_dense_germs c (2 * c) e S A hS hAS hSA x hx
    ((hS x hx).mp hxS) e.source hN
    (relativeCohomologyMap ℚ (2 * c) (a3b4_neighborhoodPairMap e.source S) β)
    (chartNormalProjectionCoclass (Fin r → ℂ) c e S hS e.source (Set.Subset.refl _)) ?_
  · rw [chartNormalProjectionCoclass_restrict] at hd
    convert hd using 1
    rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp]
    rfl
  · intro b hb
    obtain ⟨W, hW, hWo, hbW, heq⟩ := hloc r e hS hhol b hb
    refine ⟨W, hW, hWo, hbW, ?_⟩
    rw [chartNormalProjectionCoclass_restrict]
    rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp]
    exact heq

#print axioms a3b5_isCycleClass_of_dense_normalization
end HodgeLean.Adapters
