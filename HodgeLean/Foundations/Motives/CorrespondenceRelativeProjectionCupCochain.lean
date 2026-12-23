module

public import HodgeLean.Foundations.Motives.CorrespondenceTensorScalarNaturality
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeTensorScalarCochain
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeProductAlexanderWhitney
public import HodgeLean.Foundations.Library.Singular.ProductTensorCupCochain

@[expose] public section

/-! # Original relative Alexander--Whitney cochains and projection cups -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology.Singular AlgebraicTopology.Simplicial
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The relative Alexander--Whitney scalar cochain has exactly the original
ambient projection-cup cochain under the relative quotient projection. -/
theorem rightRelativeTensorScalarCochain_AW_projection
    (X : TopCat.{0}) (P : TopPair.{0}) (p q : ℕ)
    (φ : Module.Dual ℚ ((rationalChains X).X p)) (ψ : RelativeCochain ℚ P q) :
    ((rightRelativeTensorScalarCochain X P p q φ ψ).comp
        ((rightRelativeAlexanderWhitney X P).f (p + q)).hom).comp
        ((relativeChainProjection ℚ (rightProductPair X P)).f (p + q)).hom =
      cupCochain (TopCat.of (X × P.fst)) p q
        (cochainMap ℚ (TopCat.toSSet.map (productFirst X P.fst)) p φ)
        (cochainMap ℚ (TopCat.toSSet.map (productSecond X P.fst)) q
          (relativeCochainToAbsolute ℚ P q ψ)) := by
  ext z
  have haw := congrArg (fun f => (f.f (p + q)).hom z)
    (rightRelativeAlexanderWhitney_quotient X P)
  have hfac := congrArg (fun f => (f.f (p + q)).hom
    (productAlexanderWhitneyDegree X P.fst (p + q) z))
    (rightRelativeTensorFactorProjection_quotient X P)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at haw hfac
  change tensorScalarCochain (rationalChains X) ((relativeChainFunctor ℚ).obj P) p q φ ψ
    (((rightRelativeTensorFactorProjection X P).f (p + q)).hom
      (((rightRelativeAlexanderWhitney X P).f (p + q)).hom
        (((relativeChainProjection ℚ (rightProductPair X P)).f (p + q)).hom z))) = _
  have ht := LinearMap.congr_fun
    (tensorScalarCochain_tensorHom (𝟙 (rationalChains X)) (relativeChainProjection ℚ P)
      p q φ ψ) (productAlexanderWhitneyDegree X P.fst (p + q) z)
  simp only [HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.comp_id] at ht
  let θ := tensorScalarCochain (rationalChains X) ((relativeChainFunctor ℚ).obj P) p q φ ψ
  exact (congrArg (fun v => θ (((rightRelativeTensorFactorProjection X P).f (p + q)).hom v))
    haw).trans ((congrArg θ hfac).trans (ht.trans (LinearMap.congr_fun
      (tensorScalarCochain_AW X P.fst p q φ (relativeCochainToAbsolute ℚ P q ψ)) z)))

end HodgeLean.Foundations.Motives
