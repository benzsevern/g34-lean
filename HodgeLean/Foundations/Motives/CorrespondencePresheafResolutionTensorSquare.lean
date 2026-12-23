module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafResolutionTensorSourceHomotopy
public import HodgeLean.Foundations.Motives.CorrespondenceHypercohomologyHomotopy

@[expose] public section

/-! # The actual source tensor square on hypercohomology
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The actual presheaf tensor resolution square commutes on hypercohomology. -/
theorem presheafResolutionTensorSource_hypercohomology (X : Over (Spec ↧ℂ))
    {K L K' L' : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of (ComplexPoint X))) ℕ}
    (R : NonnegativeInjectiveComplexResolution
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj K))
    (R' : NonnegativeInjectiveComplexResolution
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj K'))
    (S : NonnegativeInjectiveComplexResolution
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj L))
    (S' : NonnegativeInjectiveComplexResolution
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj L'))
    (u : K ⟶ K') (v : L ⟶ L') (n : ℤ)
    (γ : ℍ^n(X;
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
        (additiveTensorPresheafComplex (TopCat.of (ComplexPoint X)) K L)).extend
          ComplexShape.embeddingUpNat)) :
    hypercohomologyMap X (HomologicalComplex.extendMap
      (additiveSheafTensorComplexMap (TopCat.of (ComplexPoint X))
        (nonnegativeInjectiveComplexResolutionMap R R'
          ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map u))
        (nonnegativeInjectiveComplexResolutionMap S S'
          ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map v)))
      ComplexShape.embeddingUpNat) n
      (hypercohomologyMap X (HomologicalComplex.extendMap
        (additivePresheafTensorComparison (TopCat.of (ComplexPoint X)) K L R.complex S.complex R.ι S.ι)
          ComplexShape.embeddingUpNat) n γ) =
    hypercohomologyMap X (HomologicalComplex.extendMap
      (additivePresheafTensorComparison (TopCat.of (ComplexPoint X)) K' L' R'.complex S'.complex R'.ι S'.ι)
        ComplexShape.embeddingUpNat) n
      (hypercohomologyMap X (HomologicalComplex.extendMap
        ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map
          (additiveTensorPresheafComplexMap (TopCat.of (ComplexPoint X)) u v))
            ComplexShape.embeddingUpNat) n γ) := by
  have h := (presheafResolutionTensorSourceHomotopy (TopCat.of (ComplexPoint X)) R R' S S' u v).extend
    ComplexShape.embeddingUpNat
  rw [← hypercohomologyMap_comp_apply, ← HomologicalComplex.extendMap_comp,
    ← hypercohomologyMap_comp_apply, ← HomologicalComplex.extendMap_comp]
  exact congrArg (fun F => F γ) (hypercohomologyMap_eq_of_homotopy X h n)

end HodgeLean.Foundations.Motives
