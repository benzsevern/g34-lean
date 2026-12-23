module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCupCapChains
public import HodgeLean.Adapters.CycleClassDivisorProduct2Defs
import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! # Relative cap on the original complement-small chain quotient
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology.Singular AlgebraicTopology.Simplicial
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual triad cap lift annihilates the original complement-small
inclusion used to construct the retained supported cup.
Source: Hatcher, Algebraic Topology, §3.3, relative cap support. -/
theorem smallInclusion_triadCapLift_zero (X : TopCat.{0}) (S T : Set X) (p q : ℕ)
    (u : RelativeCochain ℚ (TopPair.ofSubset (X := X) Sᶜ) p) :
    (ccm14_smallInclusion X S T).f (p + q) ≫ triadCapLiftHom ℚ X Sᶜ Tᶜ p q u = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro v
  have h := LinearMap.congr_fun (ccm13_relativeCupLift_small_zero X S T p q u v) w
  change v (triadCapLift ℚ X Sᶜ Tᶜ p q u ((ccm14_smallInclusion X S T).f (p + q) w)) = 0
  exact (supported_cup_cap_lift_evaluation X S T p q u v _).symm.trans h


/-- The actual cap lift descended to the original complement-small quotient.
Source: Hatcher, Algebraic Topology, §3.3, relative cap products. -/
def smallRelativeCap (X : TopCat.{0}) (S T : Set X) (p q : ℕ)
    (u : RelativeCochain ℚ (TopPair.ofSubset (X := X) Sᶜ) p) :
    (ccm14_smallRelativeComplex X S T).X (p + q) →ₗ[ℚ]
      ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (X := X) Tᶜ)).X q :=
  ((ccm14_projectionIsCokernel X S T (p + q)).desc
    (CokernelCofork.ofπ (triadCapLiftHom ℚ X Sᶜ Tᶜ p q u)
      (smallInclusion_triadCapLift_zero X S T p q u))).hom

/-- Projection to the original small-relative quotient preserves the actual
relative cap lift on every ambient representative.
Source: Hatcher, Algebraic Topology, §3.3, relative cap products. -/
theorem smallRelativeCap_projection (X : TopCat.{0}) (S T : Set X) (p q : ℕ)
    (u : RelativeCochain ℚ (TopPair.ofSubset (X := X) Sᶜ) p)
    (z : (SingularChainComplex ℚ X).X (p + q)) :
    smallRelativeCap X S T p q u ((ccm14_smallProjection X S T).f (p + q) z) =
      triadCapLift ℚ X Sᶜ Tᶜ p q u z := by
  exact ConcreteCategory.congr_hom
    ((Cofork.IsColimit.π_desc (ccm14_projectionIsCokernel X S T (p + q))).trans
      (CokernelCofork.π_ofπ _ _ _)) z

#print axioms smallInclusion_triadCapLift_zero
#print axioms smallRelativeCap
#print axioms smallRelativeCap_projection
end HodgeLean.Foundations.Motives
