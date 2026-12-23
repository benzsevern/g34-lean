module

public import HodgeLean.Foundations.Motives.CorrespondenceSupportedCapEvaluation

@[expose] public section

/-! # Actual relative cocycle representatives for supported cap
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Select an actual relative cocycle representing the original cohomology
class under the original short-complex comparison.
Source: Hatcher, Algebraic Topology, §3.1, cocycles modulo coboundaries. -/
def supportedCapRepresentative (X : TopCat.{0}) (S : Set X) (p : ℕ)
    (α : RelativeCohomology ℚ (TopPair.ofSubset (X := X) Sᶜ) p) :
    LinearMap.ker (ccm15_relativeDual X S p).g.hom :=
  Classical.choose (((relativeCochainCohomologyEquiv ℚ
    (TopPair.ofSubset (X := X) Sᶜ) p).surjective.comp
      (ccm15_relativeDual X S p).moduleCatHomologyClass_surjective) α)

/-- The selected actual cocycle has exactly the original cohomology class.
Source: Hatcher, Algebraic Topology, §3.1, cocycles modulo coboundaries. -/
theorem supportedCapRepresentative_spec (X : TopCat.{0}) (S : Set X) (p : ℕ)
    (α : RelativeCohomology ℚ (TopPair.ofSubset (X := X) Sᶜ) p) :
    relativeCochainCohomologyEquiv ℚ (TopPair.ofSubset (X := X) Sᶜ) p
      ((ccm15_relativeDual X S p).moduleCatHomologyClass (supportedCapRepresentative X S p α)) = α :=
  Classical.choose_spec (((relativeCochainCohomologyEquiv ℚ
    (TopPair.ofSubset (X := X) Sᶜ) p).surjective.comp
      (ccm15_relativeDual X S p).moduleCatHomologyClass_surjective) α)

#print axioms supportedCapRepresentative
#print axioms supportedCapRepresentative_spec
end HodgeLean.Foundations.Motives
