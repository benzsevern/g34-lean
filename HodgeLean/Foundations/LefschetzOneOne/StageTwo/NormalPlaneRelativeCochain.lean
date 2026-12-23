module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.NormalPlaneRelativeDifferential
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ActualRelativeCochain

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The actual relative normal cochain obtained from the differential of the logarithmic extension.
Source: Bredon, Sheaf Theory, III.1; relativeCochainOfAmbient. -/
def normalPlaneRelativeLogarithmicCochain :
    Module.Dual ℚ (((relativeChainFunctor ℚ).obj (puncturedPair ℝ 2)).X 2) :=
  relativeCochainOfAmbient ℚ (puncturedPair ℝ 2) 2
    (normalPlaneLogarithmicExtension.comp
      (((chainPairFunctor ℚ).obj (puncturedPair ℝ 2)).right.d 2 1).hom)
    normalPlaneLogarithmicExtension_differential_restrict_zero

/-- The actual relative logarithmic cochain evaluates to positive one on the retained standard relative normal simplex.
Source: Voisin I, Theorem 11.31; normalPlaneLogarithmicExtension_differential_simplex. -/
theorem normalPlaneRelativeLogarithmicCochain_simplex :
    normalPlaneRelativeLogarithmicCochain ((standardLocalChain ℚ 2).hom 1) = 1 := by
  have h := relativeCochainOfAmbient_projection ℚ (puncturedPair ℝ 2) 2
    (normalPlaneLogarithmicExtension.comp
      (((chainPairFunctor ℚ).obj (puncturedPair ℝ 2)).right.d 2 1).hom)
    normalPlaneLogarithmicExtension_differential_restrict_zero
  have he := congrFun (congrArg DFunLike.coe h) ((standardAmbientSimplexChain ℚ 2).hom 1)
  exact he.trans normalPlaneLogarithmicExtension_differential_simplex

#print axioms normalPlaneRelativeLogarithmicCochain_simplex
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
