module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5Defs

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs

theorem a3b5_comparison_restrict (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (S : Closeds (ComplexPoint X)) (n : ℕ) (W : Set (ComplexPoint X))
    (u : H_[S]^n(X; ℚ)) :
    relativeCohomologyMap ℚ n (a3b4_neighborhoodPairMap W (S : Set (ComplexPoint X)))
      (ccm16_supportedComparison X S n u) = a3b5_restrict X S n W u := by
  change relativeCohomologyMap ℚ n (a3b4_neighborhoodPairMap W _)
    (relativeCohomologyMap ℚ n (ccm16_fullPairIso _ _).hom
      (supportedSingularClass X S n u)) = _
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp]
  rfl

theorem a3b5_enlarge_self {T : TopCat.{0}} (S : Set T) (n : ℕ)
    (h : S ⊆ S) (u : RelativeCohomology ℚ (TopPair.ofSubset Sᶜ) n) :
    a3b5_enlarge h n u = u := by
  have he : a3b4_supportPairMap (𝟙 T) S S (fun _ hz => h hz) = 𝟙 _ := by
    rfl
  rw [a3b5_enlarge, he, relativeCohomologyMap_id]
  rfl

theorem a3b5_normalized_restrict (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (S : Closeds (ComplexPoint X)) (γ : AlgebraicCycle X.left ℚ) (c : ℕ)
    (hS : (S : Set (ComplexPoint X)) ⊆ a3b4_cycleSupport X.hom γ)
    (hEq : a3b4_cycleSupport X.hom γ = (S : Set (ComplexPoint X)))
    (u : H_[S]^(2 * c)(X; ℚ))
    (hu : a3b4_IsCycleClass X.hom γ c
      (a3b5_enlarge hS (2 * c) (ccm16_supportedComparison X S (2 * c) u)))
    (r : ℕ) (e : OpenPartialHomeomorph (ComplexPoint X) ((Fin r → ℂ) × (Fin c → ℂ)))
    (he : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (a : ComplexPoint X) (hae : a ∈ e.source) (haS : a ∈ S)
    (hhol : a3b4_IsHolChart X.hom e) :
    ∃ (W : Set (ComplexPoint X)) (hW : W ⊆ e.source), IsOpen W ∧ a ∈ W ∧
      a3b5_restrict X S (2 * c) W u = a3b4_multiplicity X.hom γ a •
        chartNormalProjectionCoclass (Fin r → ℂ) c e (S : Set (ComplexPoint X)) he W hW := by
  unfold a3b4_IsCycleClass at hu
  generalize a3b4_cycleSupport X.hom γ = G at hS hu hEq
  cases hEq
  obtain ⟨W, hW, hopen, haW, h⟩ := hu r e he a hae haS hhol
  rw [a3b5_enlarge_self] at h
  exact ⟨W, hW, hopen, haW, (a3b5_comparison_restrict X S (2 * c) W u).symm.trans h⟩

theorem a3b5_restrict_enlarge (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {S T : Closeds (ComplexPoint X)} (h : S ≤ T) (n : ℕ) (W : Set (ComplexPoint X))
    (u : H_[S]^n(X; ℚ)) :
    a3b5_restrict X T n W (supportEnlarge X h n u) =
      relativeCohomologyMap ℚ n (neighborhoodSupportEnlargePairMap W h)
        (a3b5_restrict X S n W u) := by
  unfold a3b5_restrict
  rw [supportedSingularClass_restrict]
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp,
    ← LinearMap.comp_apply, ← relativeCohomologyMap_comp]
  rfl

theorem a3b5_chartCoclass_enlarge {M E : Type} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℕ)
    (e : OpenPartialHomeomorph M (E × (Fin c → ℂ))) (S T : Set M) (h : S ⊆ T)
    (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (hT : ∀ y ∈ e.source, y ∈ T ↔ (e y).2 = 0)
    (W : Set M) (hW : W ⊆ e.source) :
    relativeCohomologyMap ℚ (2 * c) (neighborhoodSupportEnlargePairMap W h)
      (chartNormalProjectionCoclass E c e S hS W hW) =
        chartNormalProjectionCoclass E c e T hT W hW := by
  unfold chartNormalProjectionCoclass
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp]
  rfl

#print axioms a3b5_comparison_restrict
#print axioms a3b5_enlarge_self
#print axioms a3b5_normalized_restrict
#print axioms a3b5_restrict_enlarge
#print axioms a3b5_chartCoclass_enlarge
end HodgeLean.Adapters
