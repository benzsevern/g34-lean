module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegerConstantPresheaf
public import Mathlib.CategoryTheory.Sites.LocallyInjective

@[expose] public section

/-! Local injectivity of actual constant integer functions on analytic opens. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Literal constant integer functions form a locally injective presheaf map.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I, Theorem 11.30. -/
theorem integerConstantPresheaf_locallyInjective (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :
    CategoryTheory.Presheaf.IsLocallyInjective
      (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) (integerConstantPresheafMap X) := by
  constructor
  intro U n m h x hx
  change ℤ at n m
  have he := congrArg (fun f => f.val ⟨x, hx⟩) h
  change (n : ℂ) = (m : ℂ) at he
  have hnm : n = m := Int.cast_injective he
  refine ⟨U.unop, 𝟙 _, ?_, hx⟩
  change n = m
  exact hnm

#print axioms integerConstantPresheaf_locallyInjective
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
