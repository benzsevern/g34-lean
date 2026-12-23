module

public import HodgeLean.Foundations.Motives.CorrespondenceSupportedCapCohomology
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeHomologyEvaluationExt

@[expose] public section

/-! # Actual bilinear cap on the retained relative support groups
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Actual supported cap, linear in its original relative cohomology input
and its original intersection-relative homology input.
Source: Hatcher, Algebraic Topology, §3.3, relative cap products. -/
def supportedCapCohomologyLinear (X : TopCat.{0}) (S T : Closeds X) (p q : ℕ) :
    RelativeCohomology ℚ (TopPair.ofSubset (X := X) (S : Set X)ᶜ) p →ₗ[ℚ]
      (RelativeHomology ℚ (TopPair.ofSubset (X := X) ((S ⊓ T : Closeds X) : Set X)ᶜ) (p + q) →ₗ[ℚ]
        RelativeHomology ℚ (TopPair.ofSubset (X := X) (T : Set X)ᶜ) q) where
  toFun := supportedCapCohomologyMap X S T p q
  map_add' α α' := by
    apply LinearMap.ext
    intro w
    apply relative_homology_eq_of_evaluations_eq
    intro β
    change relativeCohomologyEquivDualHomology ℚ _ q β
      (supportedCapCohomologyMap X S T p q (α + α') w) =
      relativeCohomologyEquivDualHomology ℚ _ q β
        (supportedCapCohomologyMap X S T p q α w + supportedCapCohomologyMap X S T p q α' w)
    rw [map_add, supportedCapCohomologyMap_evaluation,
      supportedCapCohomologyMap_evaluation, supportedCapCohomologyMap_evaluation]
    simp only [map_add, LinearMap.add_apply]
  map_smul' c α := by
    apply LinearMap.ext
    intro w
    apply relative_homology_eq_of_evaluations_eq
    intro β
    change relativeCohomologyEquivDualHomology ℚ _ q β
      (supportedCapCohomologyMap X S T p q (c • α) w) =
      relativeCohomologyEquivDualHomology ℚ _ q β (c • supportedCapCohomologyMap X S T p q α w)
    rw [map_smul, supportedCapCohomologyMap_evaluation, supportedCapCohomologyMap_evaluation]
    simp only [map_smul, LinearMap.smul_apply]

/-- Actual bilinear supported cap evaluates exactly as the original
intersection-supported cup on the original relative groups.
Source: Hatcher, Algebraic Topology, §3.3, cup-cap evaluation. -/
theorem supportedCapCohomologyLinear_evaluation (X : TopCat.{0}) (S T : Closeds X) (p q : ℕ)
    (α : RelativeCohomology ℚ (TopPair.ofSubset (X := X) (S : Set X)ᶜ) p)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := X) (T : Set X)ᶜ) q)
    (w : RelativeHomology ℚ (TopPair.ofSubset (X := X) ((S ⊓ T : Closeds X) : Set X)ᶜ) (p + q)) :
    relativeCohomologyEquivDualHomology ℚ (TopPair.ofSubset (X := X) (T : Set X)ᶜ) q β
      (supportedCapCohomologyLinear X S T p q α w) =
      relativeCohomologyEquivDualHomology ℚ
        (TopPair.ofSubset (X := X) ((S ⊓ T : Closeds X) : Set X)ᶜ) (p + q)
        (ccm15_relativeCup X S T p q α β) w :=
  supportedCapCohomologyMap_evaluation X S T p q α β w

#print axioms supportedCapCohomologyLinear
#print axioms supportedCapCohomologyLinear_evaluation
end HodgeLean.Foundations.Motives
