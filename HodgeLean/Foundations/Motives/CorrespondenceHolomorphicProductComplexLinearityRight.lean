module

public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicComplexProductScalarRight
public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicScalarSheafification
public import HodgeLean.Foundations.Motives.CorrespondencePresheafProductThreeMaps
public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicFullSourceProductComparison

@[expose] public section

/-! # Complex linearity of actual holomorphic hypercohomology multiplication
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Actual holomorphic hypercohomology multiplication is complex linear in its second factor. -/
theorem holomorphicHypercohomologyProduct_smul_right (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] (p q : ℕ) (c : ℂ)
    (a : H_dR^(p : ℤ)(X)) (b : H_dR^(q : ℤ)(X)) :
    holomorphicHypercohomologyProduct X p q a (c • b) =
      c • holomorphicHypercohomologyProduct X p q a b := by
  let Y := TopCat.of (ComplexPoint X)
  let S := additiveSheafificationComplexFunctor Y
  let K := holomorphicDeRhamPresheafComplex X (TopologicalSpace.dim X.left)
  let A := nonnegativeInjectiveComplexResolution (S.obj K)
  let e : (S.obj K).extend ComplexShape.embeddingUpNat ⟶ Ω•(X) := HomologicalComplex.extendMap
    (holomorphicDeRhamSheafificationIso X (TopologicalSpace.dim X.left)).hom
    ComplexShape.embeddingUpNat
  let f := HomologicalComplex.extendMap
    (S.map (holomorphicDeRhamPresheafComplexScalar X (TopologicalSpace.dim X.left) c))
    ComplexShape.embeddingUpNat
  let μ := holomorphicDeRhamPresheafComplexProduct X (TopologicalSpace.dim X.left)
  letI := holomorphicPresheafResolutionTensorComparison_quasiIso X
    (TopologicalSpace.dim X.left) A A
  have he : f ≫ e = e ≫ scalarHolomorphicDeRhamComplexInt X c := by
    dsimp only [f, e, scalarHolomorphicDeRhamComplexInt]
    rw [← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp]
    exact congrArg (fun u => HomologicalComplex.extendMap u ComplexShape.embeddingUpNat)
      (holomorphicDeRhamSheafificationIso_scalar X (TopologicalSpace.dim X.left) c)
  have hs (n : ℕ)
      (z : ℍ^(n : ℤ)(X; (S.obj K).extend ComplexShape.embeddingUpNat)) :
      hypercohomologyMap X e (n : ℤ) (hypercohomologyMap X f (n : ℤ) z) =
        c • hypercohomologyMap X e (n : ℤ) z := by
    exact (hypercohomologyMap_comp_apply X f e (n : ℤ) z).symm.trans
      ((congrArg (fun u => hypercohomologyMap X u (n : ℤ) z) he).trans
        (hypercohomologyMap_comp_apply X e (scalarHolomorphicDeRhamComplexInt X c) (n : ℤ) z))
  obtain ⟨α, hα⟩ := (hypercohomologyQuasiIsoLinearEquiv X e (p : ℤ)).surjective a
  obtain ⟨β, hβ⟩ := (hypercohomologyQuasiIsoLinearEquiv X e (q : ℤ)).surjective b
  change hypercohomologyMap X e (p : ℤ) α = a at hα
  change hypercohomologyMap X e (q : ℤ) β = b at hβ
  rw [← hα, ← hβ, ← hs q β]
  let P := presheafHypercohomologyProduct X A μ p q
  have hm := presheafHypercohomologyProduct_map_three X A A μ μ
    (𝟙 K) (holomorphicDeRhamPresheafComplexScalar X (TopologicalSpace.dim X.left) c)
    (holomorphicDeRhamPresheafComplexScalar X (TopologicalSpace.dim X.left) c)
    (holomorphicDeRhamPresheafComplexProduct_scalar_right X (TopologicalSpace.dim X.left) c) p q α β
  have hm' : hypercohomologyMap X f ((p + q : ℕ) : ℤ) (P α β) =
      P α (hypercohomologyMap X f (q : ℤ) β) := by
    have hid : HomologicalComplex.extendMap (S.map (𝟙 K)) ComplexShape.embeddingUpNat =
        𝟙 ((S.obj K).extend ComplexShape.embeddingUpNat) := by
      have hi := congrArg (fun u => HomologicalComplex.extendMap u ComplexShape.embeddingUpNat)
        (S.map_id K)
      rw [HomologicalComplex.extendMap_id] at hi
      exact hi
    change hypercohomologyMap X f ((p + q : ℕ) : ℤ) (P α β) =
      P (hypercohomologyMap X (HomologicalComplex.extendMap (S.map (𝟙 K))
          ComplexShape.embeddingUpNat) (p : ℤ) α)
        (hypercohomologyMap X f (q : ℤ) β) at hm
    rw [hid] at hm
    exact hm.trans (congrArg (fun z => P z (hypercohomologyMap X f (q : ℤ) β))
      (DFunLike.congr_fun (hypercohomologyMap_id X (p : ℤ)) α))
  calc
    _ = hypercohomologyMap X e ((p + q : ℕ) : ℤ)
        (P α (hypercohomologyMap X f (q : ℤ) β)) :=
      (holomorphicFullSourceProduct_comparison X A p q _ _).symm
    _ = hypercohomologyMap X e ((p + q : ℕ) : ℤ)
        (hypercohomologyMap X f ((p + q : ℕ) : ℤ) (P α β)) :=
      congrArg (hypercohomologyMap X e ((p + q : ℕ) : ℤ)) hm'.symm
    _ = c • hypercohomologyMap X e ((p + q : ℕ) : ℤ) (P α β) := hs (p + q) (P α β)
    _ = _ := congrArg (fun z => c • z) (holomorphicFullSourceProduct_comparison X A p q α β)

end HodgeLean.Foundations.Motives
