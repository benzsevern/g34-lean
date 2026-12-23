module

public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4
public import HodgeLean.Adapters.CycleClassDivisorProduct4Construction
public import HodgeLean.Adapters.IntersectionProductStalk

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs

def a3b5_enlarge {T : TopCat.{0}} {S S' : Set T} (h : S' ⊆ S) (n : ℕ) :
    RelativeCohomology ℚ (TopPair.ofSubset (X := T) S'ᶜ) n →ₗ[ℚ]
      RelativeCohomology ℚ (TopPair.ofSubset (X := T) Sᶜ) n :=
  relativeCohomologyMap ℚ n (a3b4_supportPairMap (𝟙 T) S S' fun _ hz => h hz)

example {T : TopCat.{0}} (S : Set T) (n : ℕ) :
    RelativeCohomology ℚ (TopPair.ofSubset (X := T) Sᶜ) n →ₗ[ℚ]
      RelativeCohomology ℚ (TopPair.ofSubset (X := T) Sᶜ) n :=
  a3b5_enlarge (subset_refl S) n

def a3b5_restrict (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (S : Closeds (ComplexPoint X)) (n : ℕ) (W : Set (ComplexPoint X))
    (u : H_[S]^n(X; ℚ)) :
    RelativeCohomology ℚ (neighborhoodSupportComplementPair W (S : Set (ComplexPoint X))) n :=
  relativeCohomologyMap ℚ n
    (neighborhoodSupportInclusionPairMap
      (show W ⊆ ((⊤ : Opens (ComplexPoint X)) : Set (ComplexPoint X)) from
        fun _ _ => trivial) (S : Set (ComplexPoint X)))
    (supportedSingularClass X S n u)

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (S : Closeds (ComplexPoint X)) (n : ℕ) (W : Set (ComplexPoint X)) :
    a3b5_restrict X S n W 0 = 0 := by
  simp [a3b5_restrict]

theorem a3b5_intersection_support_le (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (x y : X.left)
    (w : (ccm3_primeIdeal X.left x ⊔ ccm3_primeIdeal X.left y).subscheme) :
    cycleComponentAnalyticClosedSupport X
        ((ccm3_primeIdeal X.left x ⊔ ccm3_primeIdeal X.left y).subschemeι w) ≤
      cycleComponentAnalyticClosedSupport X x ⊓ cycleComponentAnalyticClosedSupport X y := by
  obtain ⟨hx, hy⟩ := a3l_specializes_of_subscheme x y w
  intro a ha
  exact ⟨specializes_iff_closure_subset.mp hx ha,
    specializes_iff_closure_subset.mp hy ha⟩

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (x : X.left)
    (w : (ccm3_primeIdeal X.left x ⊔ ccm3_primeIdeal X.left x).subscheme) :
    cycleComponentAnalyticClosedSupport X
        ((ccm3_primeIdeal X.left x ⊔ ccm3_primeIdeal X.left x).subschemeι w) ≤
      cycleComponentAnalyticClosedSupport X x :=
  (a3b5_intersection_support_le X x x w).trans inf_le_left

end HodgeLean.Adapters
