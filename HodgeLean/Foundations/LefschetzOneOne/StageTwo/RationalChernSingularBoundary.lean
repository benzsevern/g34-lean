module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ExponentialSingularQuotientMap
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.CheckedRationalChernBoundary

@[expose] public section

/-! Literal rational Chern boundary comparison through actual singular zero-cochain quotients. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo
set_option quotPrecheck false in
local notation "Sheaf.H.map" => CategoryTheory.Sheaf.H.map.{0}
set_option quotPrecheck false in
local notation "Sheaf.H.δ" => CategoryTheory.Sheaf.H.δ.{0}

/-- The checked rational Chern class is the negative singular quotient boundary of the logarithmic unit class.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I, Theorem 11.31; Bredon III.1. -/
theorem checkedRationalChern_singularBoundary (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (a : analyticPicard X) :
    checkedRationalChernClass X a =
      -(Sheaf.H.δ (singularZeroQuotient_shortExact (TopCat.of (ComplexPoint X))) 1 2 rfl
        (Sheaf.H.map (unitRationalQuotient X) 1 a)) := by
  change Sheaf.H.map ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).map
    (AddCommGrpCat.ofHom (Int.castAddHom ℚ))) 2
      (-(Sheaf.H.δ (checked_exponentialSequence X) 1 2 rfl a)) = _
  rw [map_neg]
  exact congrArg Neg.neg (Sheaf.H.δ_naturality.{0} 1 2 rfl (checked_exponentialSequence X)
    (singularZeroQuotient_shortExact (TopCat.of (ComplexPoint X)))
    (exponentialToSingularQuotient X) a).symm

#print axioms checkedRationalChern_singularBoundary
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
