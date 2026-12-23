module

public import HodgeLean.Foundations.Motives.CorrespondenceSmallRelativeHomologyExcision
public import HodgeLean.Foundations.Motives.CorrespondenceSmallRelativeCapAmbientComparison

@[expose] public section

/-! # Actual relative cap through the original supported excision comparison
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology.Singular AlgebraicTopology.Simplicial
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original small-relative cap transported through the original homology
excision comparison, with intersection support in its input.
Source: Hatcher, Algebraic Topology, §3.3, relative cap products. -/
def supportedCapHomologyMap (X : TopCat.{0}) (S T : Set X)
    (hS : IsClosed S) (hT : IsClosed T) (p q : ℕ)
    (u : RelativeCochain ℚ (TopPair.ofSubset (X := X) Sᶜ) p)
    (hu : relativeCoboundary ℚ (TopPair.ofSubset (X := X) Sᶜ) p u = 0) :
    RelativeHomology ℚ (TopPair.ofSubset (X := X) (S ∩ T)ᶜ) (p + q) →ₗ[ℚ]
      RelativeHomology ℚ (TopPair.ofSubset (X := X) Tᶜ) q :=
  (smallRelativeCapHomologyMap X S T p q u hu).comp
    (smallRelativeHomologyExcision X S T hS hT (p + q)).symm.toLinearMap

/-- Inverse original excision carries an actual projected ambient class to
its original small-relative homology projection.
Source: Hatcher, Algebraic Topology, §2.1, subdivision and excision. -/
theorem smallRelativeHomologyExcision_projected_ambient (X : TopCat.{0}) (S T : Set X)
    (hS : IsClosed S) (hT : IsClosed T) (n : ℕ) (w : Homology ℚ X n) :
    (smallRelativeHomologyExcision X S T hS hT n).symm
      ((relativeHomologyProjection ℚ (TopPair.ofSubset (X := X) (S ∩ T)ᶜ) n).hom w) =
      HomologicalComplex.homologyMap (ccm14_smallProjection X S T) n w := by
  apply (smallRelativeHomologyExcision X S T hS hT n).injective
  rw [LinearEquiv.apply_symm_apply]
  have h := congrArg (fun f => HomologicalComplex.homologyMap f n)
    (show ccm14_smallProjection X S T ≫ ccm14_relativeComparison X S T =
      relativeChainProjection ℚ (TopPair.ofSubset (X := X) (S ∩ T)ᶜ) from cokernel.π_desc _ _ _)
  rw [HomologicalComplex.homologyMap_comp] at h
  exact (ConcreteCategory.congr_hom h w).symm

#print axioms supportedCapHomologyMap
#print axioms smallRelativeHomologyExcision_projected_ambient
end HodgeLean.Foundations.Motives
