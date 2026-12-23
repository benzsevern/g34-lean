module

public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicResolutionTensorQuasiIso
public import HodgeLean.Foundations.Motives.CorrespondencePresheafHypercohomologyProduct
public import HodgeLean.Foundations.Motives.CorrespondencePresheafResolutionTensorNaturality
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredTensorBilinear
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredTensorInclusionMap
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamTensorToFullInt

@[expose] public section

/-! # Full-source holomorphic multiplication on zero-cutoff classes
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Full-source multiplication on images of zero-cutoff classes is the actual cutoff tensor multiplication. -/
theorem holomorphicFullSourceProduct_zeroCutoff (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom]
    (A : NonnegativeInjectiveComplexResolution
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
        (holomorphicDeRhamPresheafComplex X (dim X.left))))
    (n m : ℕ)
    (α : ℍ^(n : ℤ)(X; filteredHolomorphicDeRhamSheafComplexInt X (dim X.left) 0))
    (β : ℍ^(m : ℤ)(X; filteredHolomorphicDeRhamSheafComplexInt X (dim X.left) 0)) :
    letI := holomorphicPresheafResolutionTensorComparison_quasiIso X (dim X.left) A A
    hypercohomologyMap X (HomologicalComplex.extendMap
      (holomorphicDeRhamSheafificationIso X (dim X.left)).hom ComplexShape.embeddingUpNat)
      ((n + m : ℕ) : ℤ)
      (presheafHypercohomologyProduct X A (holomorphicDeRhamPresheafComplexProduct X (dim X.left)) n m
        (hypercohomologyMap X (HomologicalComplex.extendMap
          ((additiveSheafificationComplexFunctor _).map
            (naturalCochainCutoffInclusion (holomorphicDeRhamPresheafComplex X (dim X.left)) 0))
          ComplexShape.embeddingUpNat) (n : ℤ) α)
        (hypercohomologyMap X (HomologicalComplex.extendMap
          ((additiveSheafificationComplexFunctor _).map
            (naturalCochainCutoffInclusion (holomorphicDeRhamPresheafComplex X (dim X.left)) 0))
          ComplexShape.embeddingUpNat) (m : ℤ) β)) =
    hypercohomologyMap X (filteredHolomorphicDeRhamTensorSheafToFullInt X 0 0)
      ((n + m : ℕ) : ℤ) (filteredHolomorphicDeRhamTensorBilinear X (dim X.left) 0 0 n m α β) := by
  let Y := TopCat.of (ComplexPoint X)
  let S := additiveSheafificationComplexFunctor Y
  let K := holomorphicDeRhamPresheafComplex X (dim X.left)
  let C := filteredHolomorphicDeRhamPresheafComplex X (dim X.left) 0
  let R := filteredHolomorphicDeRhamInjectiveResolution X (dim X.left) 0
  let i := naturalCochainCutoffInclusion K 0
  letI := holomorphicPresheafResolutionTensorComparison_quasiIso X (dim X.left) A A
  letI : QuasiIso (HomologicalComplex.extendMap
      (additivePresheafTensorComparison Y C C R.complex R.complex R.ι R.ι)
      ComplexShape.embeddingUpNat) := by
    change QuasiIso (filteredHolomorphicDeRhamInjectiveTensorComparisonInt X (dim X.left) 0 0)
    exact filteredHolomorphicDeRhamInjectiveTensorComparisonInt_quasiIso X (dim X.left) 0 0
  let t := HomologicalComplex.extendMap (S.map (additiveTensorPresheafComplexMap Y i i))
    ComplexShape.embeddingUpNat
  let μ := HomologicalComplex.extendMap (S.map (holomorphicDeRhamPresheafComplexProduct X (dim X.left)))
    ComplexShape.embeddingUpNat
  let e := HomologicalComplex.extendMap (holomorphicDeRhamSheafificationIso X (dim X.left)).hom
    ComplexShape.embeddingUpNat
  let z := filteredHolomorphicDeRhamTensorBilinear X (dim X.left) 0 0 n m α β
  have hn := presheafResolutionHypercohomologyTensorProduct_naturality X R A R A i i n m α β
  have hc : (t ≫ μ) ≫ e = filteredHolomorphicDeRhamTensorSheafToFullInt X 0 0 := by
    dsimp only [t, μ, e, filteredHolomorphicDeRhamTensorSheafToFullInt,
      holomorphicDeRhamSheafificationProduct]
    rw [← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp]
    congr 1
  change hypercohomologyMap X e ((n + m : ℕ) : ℤ)
    (hypercohomologyMap X μ ((n + m : ℕ) : ℤ) _) = _
  exact (congrArg (fun v => hypercohomologyMap X e ((n + m : ℕ) : ℤ)
    (hypercohomologyMap X μ ((n + m : ℕ) : ℤ) v)) hn.symm).trans
      ((congrArg (hypercohomologyMap X e ((n + m : ℕ) : ℤ))
        (hypercohomologyMap_comp_apply X t μ ((n + m : ℕ) : ℤ) z).symm).trans
          ((hypercohomologyMap_comp_apply X (t ≫ μ) e ((n + m : ℕ) : ℤ) z).symm.trans
            (congrArg (fun f => hypercohomologyMap X f ((n + m : ℕ) : ℤ) z) hc)))

end HodgeLean.Foundations.Motives
