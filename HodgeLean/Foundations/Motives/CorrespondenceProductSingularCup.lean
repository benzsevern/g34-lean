module

public import HodgeLean.Foundations.Motives.CorrespondenceProductSingularComparison

@[expose] public section

/-! # Actual ordered projection cups under the original product comparison
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct DirectSum
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original product comparison retains both actual projection pullbacks
and the specified equality of total degrees.
Source: Hatcher, Algebraic Topology, §3.2, naturality of the cup product. -/
theorem productSingularComparison_projection_cup (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (i j n : ℕ) (h : i + j = n) (a : HQ X i) (b : HQ Y j) :
    productSingularComparison X Y n
      ((cupProductOf (gagam_product X Y)).cup h
        (homPullback (X := X) (Y := gagam_product X Y)
          (CartesianMonoidalCategory.fst X Y) i a)
        (homPullback (X := Y) (Y := gagam_product X Y)
          (CartesianMonoidalCategory.snd X Y) j b)) =
      Singular.cup (TopCat.of (ComplexPoint X × ComplexPoint Y)) h
        (AlgebraicTopology.Singular.cohomologyMap ℚ i
          (Singular.productFirst (TopCat.of (ComplexPoint X)) (TopCat.of (ComplexPoint Y)))
          (cupComparison X i a))
        (AlgebraicTopology.Singular.cohomologyMap ℚ j
          (Singular.productSecond (TopCat.of (ComplexPoint X)) (TopCat.of (ComplexPoint Y)))
          (cupComparison Y j b)) := by
  simp only [productSingularComparison, LinearEquiv.trans_apply, cupComparison_cup,
    homPullback, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply]
  let F : TopCat.of (ComplexPoint X × ComplexPoint Y) ⟶
      TopCat.of (ComplexPoint (gagam_product X Y)) :=
    TopCat.ofHom ⟨(complexPointProdHomeomorph X Y).symm,
      (complexPointProdHomeomorph X Y).symm.continuous⟩
  change AlgebraicTopology.Singular.cohomologyMap ℚ n F _ = _
  rw [Singular.cohomologyMap_cup]
  have hf : F ≫ TopCat.ofHom (Point.continuousMap (CartesianMonoidalCategory.fst X Y)) =
      Singular.productFirst (TopCat.of (ComplexPoint X)) (TopCat.of (ComplexPoint Y)) := by
    ext z : 1
    exact congrArg Prod.fst ((complexPointProdHomeomorph X Y).apply_symm_apply z)
  have hs : F ≫ TopCat.ofHom (Point.continuousMap (CartesianMonoidalCategory.snd X Y)) =
      Singular.productSecond (TopCat.of (ComplexPoint X)) (TopCat.of (ComplexPoint Y)) := by
    ext z : 1
    exact congrArg Prod.snd ((complexPointProdHomeomorph X Y).apply_symm_apply z)
  have hfirst := congrArg (fun L => L (cupComparison X i a))
    (AlgebraicTopology.Singular.cohomologyMap_comp ℚ i F
      (TopCat.ofHom (Point.continuousMap (CartesianMonoidalCategory.fst X Y))))
  have hsecond := congrArg (fun L => L (cupComparison Y j b))
    (AlgebraicTopology.Singular.cohomologyMap_comp ℚ j F
      (TopCat.ofHom (Point.continuousMap (CartesianMonoidalCategory.snd X Y))))
  rw [hf] at hfirst
  rw [hs] at hsecond
  exact congrArg₂ (fun u v => Singular.cup (TopCat.of (ComplexPoint X × ComplexPoint Y)) h u v)
    hfirst.symm hsecond.symm

end HodgeLean.Foundations.Motives
