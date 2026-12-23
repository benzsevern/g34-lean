module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ProductScheme
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ImageDensity

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

theorem a3b5_product_map_ker {X Y B : Scheme} (p : X ⟶ B) (q : Y ⟶ B)
    (I : X.IdealSheafData) (J : Y.IdealSheafData) :
    (pullback.map (I.subschemeι ≫ p) (J.subschemeι ≫ q) p q
      I.subschemeι J.subschemeι (𝟙 B) (by simp) (by simp)).ker =
        I.comap (pullback.fst p q) ⊔ J.comap (pullback.snd p q) := by
  rw [← a3b5_productSubschemeIso_inv_ι, Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_subschemeι]

theorem a3b5_product_map_isClosedImmersion {X Y B : Scheme} (p : X ⟶ B) (q : Y ⟶ B)
    (I : X.IdealSheafData) (J : Y.IdealSheafData) :
    IsClosedImmersion (pullback.map (I.subschemeι ≫ p) (J.subschemeι ≫ q) p q
      I.subschemeι J.subschemeι (𝟙 B) (by simp) (by simp)) := by
  rw [← a3b5_productSubschemeIso_inv_ι]
  infer_instance

set_option backward.isDefEq.respectTransparency false in

theorem a3b5_product_support_dense_smoothPairs {X Y : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (q : Y ⟶ Spec (CommRingCat.of ℂ))
    [LocallyOfFiniteType p] [LocallyOfFiniteType q] [IsNoetherian (pullback p q)]
    (I : X.IdealSheafData) (J : Y.IdealSheafData)
    [IsIntegral I.subscheme] [IsIntegral J.subscheme] :
    let f := I.subschemeι ≫ p
    let g := J.subschemeι ≫ q
    let b := pullback.map f g p q I.subschemeι J.subschemeι (𝟙 _) (by simp [f]) (by simp [g])
    let i : Over.mk (pullback.fst f g ≫ f) ⟶ Over.mk (pullback.fst p q ≫ p) :=
      Over.homMk b (by simp [b, f, Category.assoc])
    a3b4_cycleSupport (pullback.fst p q ≫ p)
      (a3b3_imageCycle
        (I.comap (pullback.fst p q) ⊔ J.comap (pullback.snd p q)).subschemeι inferInstance) ⊆
      closure (Point.map i '' (Point.overOpen
        ((pullback.fst f g) ⁻¹ᵁ f.smoothLocus ⊓ (pullback.snd f g) ⁻¹ᵁ g.smoothLocus) :
          Set (ComplexPoint (Over.mk (pullback.fst f g ≫ f))))) := by
  dsimp only
  let f := I.subschemeι ≫ p
  let g := J.subschemeι ≫ q
  let b := pullback.map f g p q I.subschemeι J.subschemeι (𝟙 _) (by simp [f]) (by simp [g])
  let i : Over.mk (pullback.fst f g ≫ f) ⟶ Over.mk (pullback.fst p q ≫ p) :=
    Over.homMk b (by simp [b, f, Category.assoc])
  haveI : IsNoetherian (Over.mk (pullback.fst p q ≫ p)).left :=
    inferInstanceAs (IsNoetherian (pullback p q))
  haveI : IsClosedImmersion i.left := a3b5_product_map_isClosedImmersion p q I J
  have hc : a3b3_imageCycle i.left inferInstance =
      a3b3_imageCycle
        (I.comap (pullback.fst p q) ⊔ J.comap (pullback.snd p q)).subschemeι inferInstance := by
    simp only [a3b3_imageCycle, i, Over.homMk_left, b, f, g,
      a3b5_product_map_ker, Scheme.IdealSheafData.ker_subschemeι]
  have hs := a3b5_imageCycle_support_eq_range i
  change a3b4_cycleSupport (pullback.fst p q ≫ p)
    (a3b3_imageCycle i.left inferInstance) = Set.range (Point.map i) at hs
  rw [← hc, hs]
  exact (Point.continuous_map i).range_subset_closure_image_dense
    (a3b5_dense_product_smoothLoci f g)

#print axioms a3b5_product_support_dense_smoothPairs
#print axioms a3b5_product_map_isClosedImmersion
#print axioms a3b5_product_map_ker
end HodgeLean.Adapters
