module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ProductDensity
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5PrimeCharts

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in

theorem a3b5_product_support_dense_factorSmooth
    {Y : Scheme.{0}} (p : Y ⟶ Spec (CommRingCat.of ℂ))
    [IsNoetherian Y] [Smooth p] [IsSeparated p] (u v : Y) :
    let f := cycleComponentι Y u ≫ p
    let g := cycleComponentι Y v ≫ p
    let i : Over.mk f ⟶ Over.mk p := Over.homMk (cycleComponentι Y u) rfl
    let j : Over.mk g ⟶ Over.mk p := Over.homMk (cycleComponentι Y v) rfl
    a3b4_cycleSupport (pullback.fst p p ≫ p)
      (a3b3_imageCycle (a3b3_productIdeal p u v).subschemeι inferInstance) ⊆
      closure {a : a3b4_an (pullback.fst p p ≫ p) |
        ∃ (z : ComplexPoint (openScheme (Over.mk f) f.smoothLocus))
          (w : ComplexPoint (openScheme (Over.mk g) g.smoothLocus)),
          a3b4_anMap (q := pullback.fst p p ≫ p) (pullback.fst p p) rfl a =
            Point.map i (Point.map (openInclusion (Over.mk f) f.smoothLocus) z) ∧
          a3b4_anMap (q := pullback.fst p p ≫ p) (pullback.snd p p) pullback.condition.symm a =
            Point.map j (Point.map (openInclusion (Over.mk g) g.smoothLocus) w)} := by
  intro f g i j
  let b := pullback.map f g p p (cycleComponentι Y u) (cycleComponentι Y v)
    (𝟙 _) (by simp [f]) (by simp [g])
  let k : Over.mk (pullback.fst f g ≫ f) ⟶ Over.mk (pullback.fst p p ≫ p) :=
    Over.homMk b (by simp [b, f, Category.assoc])
  haveI : IsIntegral (ccm3_primeIdeal Y u).subscheme := inferInstanceAs (IsIntegral (cycleComponent Y u))
  haveI : IsIntegral (ccm3_primeIdeal Y v).subscheme := inferInstanceAs (IsIntegral (cycleComponent Y v))
  have hd := a3b5_product_support_dense_smoothPairs p p (ccm3_primeIdeal Y u) (ccm3_primeIdeal Y v)
  apply hd.trans
  apply closure_mono
  rintro a ⟨z, hz, rfl⟩
  let k₁ : Over.mk (pullback.fst f g ≫ f) ⟶ Over.mk f := Over.homMk (pullback.fst f g) rfl
  let k₂ : Over.mk (pullback.fst f g ≫ f) ⟶ Over.mk g :=
    Over.homMk (pullback.snd f g) pullback.condition.symm
  have hz₁ : Point.map k₁ z ∈ (Point.overOpen f.smoothLocus : Set (ComplexPoint (Over.mk f))) := hz.1
  have hz₂ : Point.map k₂ z ∈ (Point.overOpen g.smoothLocus : Set (ComplexPoint (Over.mk g))) := hz.2
  let z₁ := (openHomeomorph (Over.mk f) f.smoothLocus).symm ⟨Point.map k₁ z, hz₁⟩
  let z₂ := (openHomeomorph (Over.mk g) g.smoothLocus).symm ⟨Point.map k₂ z, hz₂⟩
  have he₁ : Point.map (openInclusion (Over.mk f) f.smoothLocus) z₁ = Point.map k₁ z :=
    congrArg Subtype.val ((openHomeomorph (Over.mk f) f.smoothLocus).apply_symm_apply _)
  have he₂ : Point.map (openInclusion (Over.mk g) g.smoothLocus) z₂ = Point.map k₂ z :=
    congrArg Subtype.val ((openHomeomorph (Over.mk g) g.smoothLocus).apply_symm_apply _)
  refine ⟨z₁, z₂, ?_, ?_⟩
  · rw [he₁]
    change Point.map (Over.homMk (pullback.fst p p) rfl) (Point.map k z) =
      Point.map i (Point.map k₁ z)
    rw [← Point.map_comp_apply, ← Point.map_comp_apply]
    congr 1
    apply Over.OverMorphism.ext
    simp [k, b, k₁, i]
  · rw [he₂]
    change Point.map (Over.homMk (pullback.snd p p) pullback.condition.symm) (Point.map k z) =
      Point.map j (Point.map k₂ z)
    rw [← Point.map_comp_apply, ← Point.map_comp_apply]
    congr 1
    apply Over.OverMorphism.ext
    simp [k, b, k₂, j]

#print axioms a3b5_product_support_dense_factorSmooth
end HodgeLean.Adapters
