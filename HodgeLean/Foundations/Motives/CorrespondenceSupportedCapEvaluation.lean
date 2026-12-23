module

public import HodgeLean.Foundations.Motives.CorrespondenceSupportedCupCapEvaluation

@[expose] public section

/-! # Actual supported cap against arbitrary relative cohomology tests
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Every actual relative cohomology test evaluates supported cap by the
original intersection-supported cup, with no choice of test representative.
Source: Hatcher, Algebraic Topology, §3.3, cup-cap evaluation. -/
theorem supported_cap_evaluation (X : TopCat.{0}) (S T : Closeds X) (p q : ℕ)
    (u : LinearMap.ker (ccm15_relativeDual X S p).g.hom)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := X) (T : Set X)ᶜ) q)
    (w : RelativeHomology ℚ (TopPair.ofSubset (X := X) ((S ⊓ T : Closeds X) : Set X)ᶜ) (p + q)) :
    let u' := relativeCohomologyCycleToCocycle ℚ (TopPair.ofSubset (X := X) (S : Set X)ᶜ) p u
    relativeCohomologyEquivDualHomology ℚ (TopPair.ofSubset (X := X) (T : Set X)ᶜ) q β
      (supportedCapHomologyMap X S T S.isClosed T.isClosed p q u'.1 u'.2 w) =
      relativeCohomologyEquivDualHomology ℚ
        (TopPair.ofSubset (X := X) ((S ⊓ T : Closeds X) : Set X)ᶜ) (p + q)
        (ccm15_relativeCup X S T p q
          (relativeCochainCohomologyEquiv ℚ (TopPair.ofSubset (X := X) (S : Set X)ᶜ) p
            ((ccm15_relativeDual X S p).moduleCatHomologyClass u)) β) w := by
  obtain ⟨v, rfl⟩ := ((relativeCochainCohomologyEquiv ℚ
    (TopPair.ofSubset (X := X) (T : Set X)ᶜ) q).surjective.comp
      (ccm15_relativeDual X T q).moduleCatHomologyClass_surjective) β
  exact (supported_cup_cap_evaluation_on_representatives X S T p q u v w).symm

#print axioms supported_cap_evaluation
end HodgeLean.Foundations.Motives
