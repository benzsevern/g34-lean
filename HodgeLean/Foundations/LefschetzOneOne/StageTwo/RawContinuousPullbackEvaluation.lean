module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.RawContinuousPullback

@[expose] public section

/-! Literal simplex evaluation of actual continuous raw cochain pullbacks. -/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory CategoryTheory.Limits AlgebraicTopology AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Actual continuous raw cochain pullback evaluates by postcomposing the literal geometric simplex.
Source: Bredon, Sheaf Theory, III.1; Mathlib SSet.ι_chainComplexMap_f. -/
theorem rawContinuousPullback_eval (S T : TopCat.{0}) (U : Opens S) (V : Opens T)
    (f : C(U, V)) (n : ℕ) (c : OpenCochains ℚ T (Opposite.op V) n)
    (σ : OpenSimplex S (Opposite.op U) n) :
    singularCochainToSimplexFunction ℚ S (Opposite.op U) n
        ((rawContinuousPullback S T U V f).f n c) σ =
      singularCochainToSimplexFunction ℚ T (Opposite.op V) n c
        ((TopCat.toSSet.map (TopCat.ofHom f)).app
          (Opposite.op (SimplexCategory.mk n)) σ) := by
  change c (((((singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).map
    (TopCat.ofHom f)).f n).hom (singularChainOfSimplex ℚ S (Opposite.op U) n σ)) =
      c (singularChainOfSimplex ℚ T (Opposite.op V) n
        ((TopCat.toSSet.map (TopCat.ofHom f)).app (Opposite.op (SimplexCategory.mk n)) σ))
  have h := SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map (TopCat.ofHom f))
    (ModuleCat.of ℚ ℚ) σ
  exact congrArg (fun k => c (k.hom 1)) h

#print axioms rawContinuousPullback_eval
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
