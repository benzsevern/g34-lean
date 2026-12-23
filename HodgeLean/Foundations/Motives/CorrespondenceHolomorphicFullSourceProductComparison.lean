module

public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicFullSourceProductCutoff
public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicHypercohomologyProductCutoff
public import HodgeLean.Foundations.Motives.CorrespondenceNaturalCutoffZeroInclusion

@[expose] public section

/-! # Identification of the two actual holomorphic hypercohomology products
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Actual full-source multiplication agrees with the filtered holomorphic hypercohomology product. -/
theorem holomorphicFullSourceProduct_comparison (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom]
    (A : NonnegativeInjectiveComplexResolution
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
        (holomorphicDeRhamPresheafComplex X (dim X.left))))
    (n m : ℕ)
    (α : ℍ^(n : ℤ)(X; ((additiveSheafificationComplexFunctor _).obj
      (holomorphicDeRhamPresheafComplex X (dim X.left))).extend ComplexShape.embeddingUpNat))
    (β : ℍ^(m : ℤ)(X; ((additiveSheafificationComplexFunctor _).obj
      (holomorphicDeRhamPresheafComplex X (dim X.left))).extend ComplexShape.embeddingUpNat)) :
    letI := holomorphicPresheafResolutionTensorComparison_quasiIso X (dim X.left) A A
    hypercohomologyMap X (HomologicalComplex.extendMap
      (holomorphicDeRhamSheafificationIso X (dim X.left)).hom ComplexShape.embeddingUpNat)
      ((n + m : ℕ) : ℤ)
      (presheafHypercohomologyProduct X A (holomorphicDeRhamPresheafComplexProduct X (dim X.left)) n m α β) =
    holomorphicHypercohomologyProduct X n m
      (hypercohomologyMap X (HomologicalComplex.extendMap
        (holomorphicDeRhamSheafificationIso X (dim X.left)).hom ComplexShape.embeddingUpNat) (n : ℤ) α)
      (hypercohomologyMap X (HomologicalComplex.extendMap
        (holomorphicDeRhamSheafificationIso X (dim X.left)).hom ComplexShape.embeddingUpNat) (m : ℤ) β) := by
  let S := additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))
  let K := holomorphicDeRhamPresheafComplex X (dim X.left)
  let i := naturalCochainCutoffInclusion K 0
  let u := HomologicalComplex.extendMap (S.map i) ComplexShape.embeddingUpNat
  let e := HomologicalComplex.extendMap (holomorphicDeRhamSheafificationIso X (dim X.left)).hom
    ComplexShape.embeddingUpNat
  letI := naturalCochainCutoffInclusion_zero_isIso K
  haveI : IsIso (S.map i) := inferInstance
  haveI : IsIso u := by
    change IsIso ((ComplexShape.embeddingUpNat.extendFunctor (AnalyticAdditiveSheaf X)).map (S.map i))
    infer_instance
  obtain ⟨a, rfl⟩ := (hypercohomologyQuasiIsoLinearEquiv X u (n : ℤ)).surjective α
  obtain ⟨b, rfl⟩ := (hypercohomologyQuasiIsoLinearEquiv X u (m : ℤ)).surjective β
  have hu : u ≫ e = filteredHolomorphicDeRhamSheafToFullInt X 0 := by
    rw [← HomologicalComplex.extendMap_comp]
    rfl
  have ha : hypercohomologyMap X e (n : ℤ) (hypercohomologyMap X u (n : ℤ) a) =
      hypercohomologyMap X (filteredHolomorphicDeRhamSheafToFullInt X 0) (n : ℤ) a :=
    (hypercohomologyMap_comp_apply X u e (n : ℤ) a).symm.trans
      (congrArg (fun f => hypercohomologyMap X f (n : ℤ) a) hu)
  have hb : hypercohomologyMap X e (m : ℤ) (hypercohomologyMap X u (m : ℤ) b) =
      hypercohomologyMap X (filteredHolomorphicDeRhamSheafToFullInt X 0) (m : ℤ) b :=
    (hypercohomologyMap_comp_apply X u e (m : ℤ) b).symm.trans
      (congrArg (fun f => hypercohomologyMap X f (m : ℤ) b) hu)
  exact (holomorphicFullSourceProduct_zeroCutoff X A n m a b).trans
    ((holomorphicHypercohomologyProduct_cutoff_images X 0 0 n m a b).symm.trans
      (congrArg₂ (fun x y => holomorphicHypercohomologyProduct X n m x y) ha.symm hb.symm))

end HodgeLean.Foundations.Motives
