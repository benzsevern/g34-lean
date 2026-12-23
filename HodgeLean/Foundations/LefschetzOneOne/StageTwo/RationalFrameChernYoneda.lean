module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FrameChernYoneda
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.CheckedRationalChernBoundary

@[expose] public section

/-! The rationalized exponential extension and its frame-class product. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo
attribute [local instance] analyticHasDerivedCategory

set_option quotPrecheck false in
local notation "Sheaf.H.map" => CategoryTheory.Sheaf.H.map.{0}

/-- The actual normalized exponential extension transported by the literal rational coefficient map.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I, Theorem 11.31. -/
def rationalExponentialClass (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :
    Abelian.Ext.{0} (SplitFrame.kernelSheaf X)
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj (AddCommGrpCat.of ℚ)) 1 :=
  (ShortComplex.ShortExact.extClass.{0} (checked_exponentialSequence X)).comp
    (Abelian.Ext.mk₀.{0} ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).map
      (AddCommGrpCat.ofHom (Int.castAddHom ℚ)))) (add_zero 1)

/-- The rational Chern class of the specified frame map is its product with the rationalized exponential extension.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I, Theorem 11.31; Weibel, §3.4. -/
theorem checkedRationalChern_frame_yoneda (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (L : AnalyticLine X) (F : FrameExtension L) :
    checkedRationalChernClass X (framePicardMap X (analyticLineClass X L)) =
      F.picardClass.comp (rationalExponentialClass X) rfl := by
  change Sheaf.H.map ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).map
    (AddCommGrpCat.ofHom (Int.castAddHom ℚ))) 2
      (checkedIntegralChernClass X (framePicardMap X (analyticLineClass X L))) = _
  rw [checkedChern_frame_yoneda X L F]
  change (F.picardClass.comp
    (ShortComplex.ShortExact.extClass.{0} (checked_exponentialSequence X)) rfl).comp
      (Abelian.Ext.mk₀.{0} ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).map
        (AddCommGrpCat.ofHom (Int.castAddHom ℚ)))) (add_zero 2) = _
  rw [Abelian.Ext.comp_assoc_of_third_deg_zero]
  rfl

#print axioms rationalExponentialClass
#print axioms checkedRationalChern_frame_yoneda
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
