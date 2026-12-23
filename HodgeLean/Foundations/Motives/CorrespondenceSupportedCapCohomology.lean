module

public import HodgeLean.Foundations.Motives.CorrespondenceSupportedCapRepresentative

@[expose] public section

/-! # Actual supported cap for arbitrary relative cohomology inputs
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Cap an actual relative cohomology class by taking an actual cocycle
representative and applying the original supported cap on homology.
Source: Hatcher, Algebraic Topology, §3.3, relative cap products. -/
def supportedCapCohomologyMap (X : TopCat.{0}) (S T : Closeds X) (p q : ℕ)
    (α : RelativeCohomology ℚ (TopPair.ofSubset (X := X) (S : Set X)ᶜ) p) :
    RelativeHomology ℚ (TopPair.ofSubset (X := X) ((S ⊓ T : Closeds X) : Set X)ᶜ) (p + q) →ₗ[ℚ]
      RelativeHomology ℚ (TopPair.ofSubset (X := X) (T : Set X)ᶜ) q :=
  let u := supportedCapRepresentative X S p α
  let u' := relativeCohomologyCycleToCocycle ℚ (TopPair.ofSubset (X := X) (S : Set X)ᶜ) p u
  supportedCapHomologyMap X S T S.isClosed T.isClosed p q u'.1 u'.2

/-- The actual supported cap of arbitrary relative cohomology inputs evaluates
by the original intersection-supported cup on the original relative groups.
Source: Hatcher, Algebraic Topology, §3.3, cup-cap evaluation. -/
theorem supportedCapCohomologyMap_evaluation (X : TopCat.{0}) (S T : Closeds X) (p q : ℕ)
    (α : RelativeCohomology ℚ (TopPair.ofSubset (X := X) (S : Set X)ᶜ) p)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := X) (T : Set X)ᶜ) q)
    (w : RelativeHomology ℚ (TopPair.ofSubset (X := X) ((S ⊓ T : Closeds X) : Set X)ᶜ) (p + q)) :
    relativeCohomologyEquivDualHomology ℚ (TopPair.ofSubset (X := X) (T : Set X)ᶜ) q β
      (supportedCapCohomologyMap X S T p q α w) =
      relativeCohomologyEquivDualHomology ℚ
        (TopPair.ofSubset (X := X) ((S ⊓ T : Closeds X) : Set X)ᶜ) (p + q)
        (ccm15_relativeCup X S T p q α β) w := by
  have h := supported_cap_evaluation X S T p q (supportedCapRepresentative X S p α) β w
  exact h.trans (congrArg (fun a => relativeCohomologyEquivDualHomology ℚ
    (TopPair.ofSubset (X := X) ((S ⊓ T : Closeds X) : Set X)ᶜ) (p + q)
      (ccm15_relativeCup X S T p q a β) w) (supportedCapRepresentative_spec X S p α))

#print axioms supportedCapCohomologyMap
#print axioms supportedCapCohomologyMap_evaluation
end HodgeLean.Foundations.Motives
