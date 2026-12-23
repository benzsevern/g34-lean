module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCupSmallEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeSupportSmallLift

@[expose] public section

/-! # Supported cup evaluation after literal support restriction -/
noncomputable section
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Restricting a class from the second support to the intersection and then
evaluating the supported cup is evaluation of the actual small-relative cup
on the specified small-relative lift of its cycle. -/
theorem relativeCup_evaluation_secondSupportCycle (Y : TopCat.{0})
    (S T : Closeds Y) (p q : ℕ)
    (u : LinearMap.ker (ccm15_relativeDual Y S p).g.hom)
    (v : LinearMap.ker (ccm15_relativeDual Y T q).g.hom)
    (z : LinearMap.ker
      (((relativeChainFunctor ℚ).obj (TopPair.ofSubset (T : Set Y)ᶜ)).sc (p + q)).g.hom) :
    relativeCohomologyEquivDualHomology ℚ
      (TopPair.ofSubset ((S ⊓ T : Closeds Y) : Set Y)ᶜ) (p + q)
      (ccm15_relativeCup Y S T p q
        (relativeCupDualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (S : Set Y)ᶜ)) p u)
        (relativeCupDualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (T : Set Y)ᶜ)) q v))
      (relativeHomologyMap ℚ (p + q) (supportIntersectionPairMap Y S T)
        ((((relativeChainFunctor ℚ).obj (TopPair.ofSubset (T : Set Y)ᶜ)).sc (p + q)).moduleCatHomologyClass z)) =
      ccm14_smallRelativeCup Y S T p q u.1 v.1
        (((relativeSupportSmallLift Y S T).f (p + q)).hom z.1) := by
  let K := (relativeChainFunctor ℚ).obj (TopPair.ofSubset (T : Set Y)ᶜ)
  let F := (HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (ComplexShape.down ℕ)
    (p + q)).map (relativeSupportSmallLift Y S T)
  let z' := ShortComplex.moduleCatCycleMap F z
  have he := relativeCup_evaluation_smallCycle Y S T p q u v z'
  have hc := ShortComplex.moduleCatHomologyClass_naturality F z
  rw [← hc] at he
  have hs := congrArg
    ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) (p + q)).map)
    (relativeSupportSmallLift_comparison Y S T)
  rw [Functor.map_comp] at hs
  have hz := congrArg (fun f => f.hom ((K.sc (p + q)).moduleCatHomologyClass z)) hs
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hz
  change relativeCohomologyEquivDualHomology ℚ _ _ _
    ((HomologicalComplex.homologyMap (ccm14_relativeComparison Y S T) (p + q)).hom
      ((HomologicalComplex.homologyMap (relativeSupportSmallLift Y S T) (p + q)).hom
        ((K.sc (p + q)).moduleCatHomologyClass z))) = _ at he
  exact (congrArg
    (relativeCohomologyEquivDualHomology ℚ _ _
      (ccm15_relativeCup Y S T p q
        (relativeCupDualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (S : Set Y)ᶜ)) p u)
        (relativeCupDualClass ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (T : Set Y)ᶜ)) q v)))
    hz.symm).trans he

end HodgeLean.Foundations.Motives
