module

public import HodgeLean.Foundations.Motives.CorrespondenceSmallRelativeCapStandardComplex
public import HodgeConjecture.Lemmas.Algebra.Homology.LinearDualNaturality

@[expose] public section

/-! # Actual cap on the original small-relative homology groups
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Actual cap by a relative cocycle on the original complement-small homology.
Source: Hatcher, Algebraic Topology, §3.3, descent of cap to homology. -/
def smallRelativeCapHomologyMap (X : TopCat.{0}) (S T : Set X) (p q : ℕ)
    (u : RelativeCochain ℚ (TopPair.ofSubset (X := X) Sᶜ) p)
    (hu : relativeCoboundary ℚ (TopPair.ofSubset (X := X) Sᶜ) p u = 0) :
    (ccm14_smallRelativeComplex X S T).homology (p + q) →ₗ[ℚ]
      RelativeHomology ℚ (TopPair.ofSubset (X := X) Tᶜ) q :=
  (ShortComplex.homologyMap (smallRelativeCapShortComplexHom X S T p q u hu)).hom

/-- On actual cycle classes, descended small-relative cap is represented by
its original short-complex cycle map.
Source: Hatcher, Algebraic Topology, §3.3, cap on represented classes. -/
theorem smallRelativeCapHomologyMap_on_class (X : TopCat.{0}) (S T : Set X) (p q : ℕ)
    (u : RelativeCochain ℚ (TopPair.ofSubset (X := X) Sᶜ) p)
    (hu : relativeCoboundary ℚ (TopPair.ofSubset (X := X) Sᶜ) p u = 0)
    (z : LinearMap.ker ((ccm14_smallRelativeComplex X S T).sc (p + q)).g.hom) :
    smallRelativeCapHomologyMap X S T p q u hu
      (((ccm14_smallRelativeComplex X S T).sc (p + q)).moduleCatHomologyClass z) =
      ((((relativeChainFunctor ℚ).obj (TopPair.ofSubset (X := X) Tᶜ)).sc q).moduleCatHomologyClass
        (ShortComplex.moduleCatCycleMap (smallRelativeCapShortComplexHom X S T p q u hu) z)) :=
  ShortComplex.moduleCatHomologyClass_naturality _ z

#print axioms smallRelativeCapHomologyMap
#print axioms smallRelativeCapHomologyMap_on_class
end HodgeLean.Foundations.Motives
