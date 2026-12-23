module

public import HodgeLean.Foundations.Motives.CorrespondenceInjectiveResolutionMap
public import HodgeLean.Foundations.Motives.CorrespondencePresheafTensorComparisonSource
public import HodgeLean.Foundations.Motives.CorrespondencePresheafTensorComparisonTarget
public import HodgeLean.Foundations.Motives.CorrespondencePresheafTensorComparisonHomotopy

@[expose] public section

/-! # Resolution squares for actual presheaf tensor sources
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- The actual presheaf tensor comparison square over two source maps commutes up to homotopy. -/
def presheafResolutionTensorSourceHomotopy (Y : TopCat.{0})
    {K L K' L' : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ}
    (R : NonnegativeInjectiveComplexResolution ((additiveSheafificationComplexFunctor Y).obj K))
    (R' : NonnegativeInjectiveComplexResolution ((additiveSheafificationComplexFunctor Y).obj K'))
    (S : NonnegativeInjectiveComplexResolution ((additiveSheafificationComplexFunctor Y).obj L))
    (S' : NonnegativeInjectiveComplexResolution ((additiveSheafificationComplexFunctor Y).obj L'))
    (u : K ⟶ K') (v : L ⟶ L') :
    Homotopy
      (additivePresheafTensorComparison Y K L R.complex S.complex R.ι S.ι ≫
        additiveSheafTensorComplexMap Y
          (nonnegativeInjectiveComplexResolutionMap R R' ((additiveSheafificationComplexFunctor Y).map u))
          (nonnegativeInjectiveComplexResolutionMap S S' ((additiveSheafificationComplexFunctor Y).map v)))
      ((additiveSheafificationComplexFunctor Y).map (additiveTensorPresheafComplexMap Y u v) ≫
        additivePresheafTensorComparison Y K' L' R'.complex S'.complex R'.ι S'.ι) :=
  (Homotopy.ofEq (additivePresheafTensorComparison_target Y K L R.ι S.ι
    (nonnegativeInjectiveComplexResolutionMap R R' ((additiveSheafificationComplexFunctor Y).map u))
    (nonnegativeInjectiveComplexResolutionMap S S' ((additiveSheafificationComplexFunctor Y).map v)))).trans
      ((additivePresheafTensorComparisonHomotopy Y K L R'.complex S'.complex
        (nonnegativeInjectiveComplexResolutionMapHomotopy R R'
          ((additiveSheafificationComplexFunctor Y).map u))
        (nonnegativeInjectiveComplexResolutionMapHomotopy S S'
          ((additiveSheafificationComplexFunctor Y).map v))).trans
        (Homotopy.ofEq (additivePresheafTensorComparison_source Y R'.complex S'.complex
          u v R'.ι S'.ι)))

end HodgeLean.Foundations.Motives
