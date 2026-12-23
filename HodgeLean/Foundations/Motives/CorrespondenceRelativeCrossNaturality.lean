module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCrossChain
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeProductPairMap
public import HodgeLean.Foundations.Motives.CorrespondenceFixedLeftCrossNaturality

@[expose] public section

/-! # Original relative cross chains under actual maps of pairs
-/
noncomputable section
open CategoryTheory Limits AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual relative cross-chain construction retains the original map of
pairs on both the target factor and the original ambient product pair.
Source: Hatcher, Algebraic Topology, §3.2, naturality of relative cross products. -/
theorem rightRelativeCrossChain_naturality (X : TopCat.{0}) {P Q : TopPair.{0}}
    (f : P ⟶ Q) (p q : ℕ) (c : (rationalChains X).X p) :
    (((relativeChainFunctor ℚ).map (rightProductPairMap X f)).f (p + q)).hom.comp
        (rightRelativeCrossChain X P p q c).hom =
      (rightRelativeCrossChain X Q p q c).hom.comp
        (((relativeChainFunctor ℚ).map f).f q).hom := by
  ext z
  let π := (relativeChainProjection ℚ P).f q
  letI : Epi π := Cofork.IsColimit.epi
    (relativeChainProjectionComponentIsCokernelForCap ℚ P q)
  obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective π).mp inferInstance z
  change (((relativeChainFunctor ℚ).map (rightProductPairMap X f)).f (p + q)).hom
      ((rightRelativeCrossChain X P p q c).hom
        (((relativeChainProjection ℚ P).f q).hom v)) =
    (rightRelativeCrossChain X Q p q c).hom
      ((((relativeChainFunctor ℚ).map f).f q).hom
        (((relativeChainProjection ℚ P).f q).hom v))
  rw [rightRelativeCrossChain_projection_apply]
  let u := ((tensorProductComparison X P.fst).f (p + q)).hom
    (tensorChainFixedLeft X P.fst p q c v)
  have hprod := congrArg (fun k => (k.f (p + q)).hom u)
    (TopPair.Homotopy.relativeChainProjection_naturality (R := ℚ) (rightProductPairMap X f))
  have hpair := congrArg (fun k => (k.f q).hom v)
    (TopPair.Homotopy.relativeChainProjection_naturality (R := ℚ) f)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at hprod hpair
  change (((relativeChainFunctor ℚ).map (rightProductPairMap X f)).f (p + q)).hom
      (((relativeChainProjection ℚ (rightProductPair X P)).f (p + q)).hom u) = _
  rw [hprod, hpair, rightRelativeCrossChain_projection_apply]
  dsimp only [u]
  exact congrArg (((relativeChainProjection ℚ (rightProductPair X Q)).f (p + q)).hom)
    (fixedLeftCrossChain_right_naturality X (TopPair.Hom.fst f) p q c v)

end HodgeLean.Foundations.Motives
