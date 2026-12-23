module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeTensorBidegree

@[expose] public section

/-! # Actual fixed-left tensors on original relative singular chains
-/
noncomputable section
open CategoryTheory Limits AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Original subspace chains vanish in every actual fixed-left relative tensor
bidegree.
Source: Hatcher, Algebraic Topology, §3.2, relative chain cross products. -/
theorem tensorChainFixedLeft_subspace_zero (X : TopCat.{0}) (P : TopPair.{0})
    (p q : ℕ) (c : (rationalChains X).X p) :
    ((chainPairFunctor ℚ).obj P).hom.f q ≫
      (ModuleCat.ofHom (tensorChainFixedLeft X P.fst p q c)) ≫
      (cokernel.π (rightProductTensorInclusion X P)).f (p + q) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  have h := congrArg (fun k => (k.f (p + q)).hom
    (tensorChainFixedLeft X P.snd p q c v))
    (cokernel.condition (rightProductTensorInclusion X P))
  have hn := tensorChainFixedLeft_right_naturality X P.map p q c v
  change ((cokernel.π (rightProductTensorInclusion X P)).f (p + q)).hom
    (((rationalTensorChainMap (𝟙 X) P.map).f (p + q)).hom
      (tensorChainFixedLeft X P.snd p q c v)) = 0 at h
  rw [hn] at h
  exact h

/-- An actual first-factor chain tensors with original relative second-factor
chains by their original quotient universal property.
Source: Hatcher, Algebraic Topology, §3.2, relative chain cross products. -/
def rightRelativeTensorFixedLeft (X : TopCat.{0}) (P : TopPair.{0})
    (p q : ℕ) (c : (rationalChains X).X p) :
    RelativeChainGroup ℚ P q ⟶ (rightRelativeTensorChains X P).X (p + q) :=
  (relativeChainProjectionComponentIsCokernelForCap ℚ P q).desc
    (CokernelCofork.ofπ
      (ModuleCat.ofHom (tensorChainFixedLeft X P.fst p q c) ≫
        (cokernel.π (rightProductTensorInclusion X P)).f (p + q))
      (tensorChainFixedLeft_subspace_zero X P p q c))

/-- The original fixed-left relative tensor has the actual quotient square.
Source: Hatcher, Algebraic Topology, §3.2, relative chain cross products. -/
theorem rightRelativeTensorFixedLeft_quotient (X : TopCat.{0}) (P : TopPair.{0})
    (p q : ℕ) (c : (rationalChains X).X p) :
    (relativeChainProjection ℚ P).f q ≫ rightRelativeTensorFixedLeft X P p q c =
      ModuleCat.ofHom (tensorChainFixedLeft X P.fst p q c) ≫
        (cokernel.π (rightProductTensorInclusion X P)).f (p + q) :=
  (Cofork.IsColimit.π_desc
    (relativeChainProjectionComponentIsCokernelForCap ℚ P q)
    (t := CokernelCofork.ofπ _ (tensorChainFixedLeft_subspace_zero X P p q c))).trans
    (CokernelCofork.π_ofπ _ _ _)

end HodgeLean.Foundations.Motives
