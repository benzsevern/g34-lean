module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.NormalPlaneRelativeCochain
public import Mathlib.Algebra.Homology.ConcreteCategory

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The actual relative logarithmic cochain is a cocycle, since its ambient representative is a differential.
Source: Bredon, Sheaf Theory, III.1; relativeCochainOfAmbient_cocycle. -/
theorem normalPlaneRelativeLogarithmicCochain_cocycle :
    normalPlaneRelativeLogarithmicCochain.comp
      (((relativeChainFunctor ℚ).obj (puncturedPair ℝ 2)).d 3 2).hom = 0 := by
  apply relativeCochainOfAmbient_cocycle ℚ (puncturedPair ℝ 2) 2 3
  apply LinearMap.ext
  intro x
  change normalPlaneLogarithmicExtension
    ((((chainPairFunctor ℚ).obj (puncturedPair ℝ 2)).right.d 2 1)
      ((((chainPairFunctor ℚ).obj (puncturedPair ℝ 2)).right.d 3 2) x)) = 0
  have h := ConcreteCategory.congr_hom
    (((chainPairFunctor ℚ).obj (puncturedPair ℝ 2)).right.d_comp_d 3 2 1) x
  change (((chainPairFunctor ℚ).obj (puncturedPair ℝ 2)).right.d 2 1)
    ((((chainPairFunctor ℚ).obj (puncturedPair ℝ 2)).right.d 3 2) x) = 0 at h
  rw [h, map_zero]

#print axioms normalPlaneRelativeLogarithmicCochain_cocycle
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
