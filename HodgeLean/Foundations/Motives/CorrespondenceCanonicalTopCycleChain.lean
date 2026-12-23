module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalTopCycle
public import HodgeLean.Foundations.Library.Singular.ProductModels

@[expose] public section

/-! # An actual singular-chain representative of the original canonical top cycle
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Choose a cycle in the original singular cycle object representing the
original trace-normalized top homology class.
Source: Hatcher, Algebraic Topology, §2.1, cycles and homology quotients. -/
def canonicalTopCycleLift (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) :
    (rationalChains (TopCat.of (ComplexPoint X))).cycles (2 * n) :=
  Classical.choose ((ModuleCat.epi_iff_surjective
    ((rationalChains (TopCat.of (ComplexPoint X))).homologyπ (2 * n))).mp
      inferInstance (canonicalTopCycle X n hX))

/-- The chosen original singular cycle has exactly the original canonical
homology class.
Source: Hatcher, Algebraic Topology, §2.1, homology quotients. -/
theorem canonicalTopCycleLift_class (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) :
    ((rationalChains (TopCat.of (ComplexPoint X))).homologyπ (2 * n)).hom
      (canonicalTopCycleLift X n hX) = canonicalTopCycle X n hX :=
  Classical.choose_spec ((ModuleCat.epi_iff_surjective
    ((rationalChains (TopCat.of (ComplexPoint X))).homologyπ (2 * n))).mp
      inferInstance (canonicalTopCycle X n hX))

/-- An actual singular chain representing the original canonical top class.
Source: Hatcher, Algebraic Topology, §2.1, homology quotients. -/
def canonicalTopCycleChain (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) :
    (rationalChains (TopCat.of (ComplexPoint X))).X (2 * n) :=
  ((rationalChains (TopCat.of (ComplexPoint X))).iCycles (2 * n)).hom
    (canonicalTopCycleLift X n hX)

/-- The actual canonical top-chain representative has zero original boundary.
Source: Hatcher, Algebraic Topology, §2.1, singular cycles. -/
theorem canonicalTopCycleChain_boundary (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) :
    ((rationalChains (TopCat.of (ComplexPoint X))).d (2 * n) (2 * n - 1)).hom
      (canonicalTopCycleChain X n hX) = 0 :=
  congrArg (fun k => k.hom (canonicalTopCycleLift X n hX))
    ((rationalChains (TopCat.of (ComplexPoint X))).iCycles_d (2 * n) (2 * n - 1))

end HodgeLean.Foundations.Motives
