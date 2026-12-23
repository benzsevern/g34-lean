module

public import HodgeLean.Foundations.Motives.CorrespondenceProductPairing

@[expose] public section

/-! # Product morphisms on projection cups
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- A product morphism pulls back the first factor and preserves the second factor. -/
theorem prodMap_pullback_projectionCup {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) (Z : Over (Spec ↧ℂ))
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (u v k : ℕ) (h : u + v = k) (b : HQ Y u) (c : HQ Z v) :
    homPullback (X := gagam_product Y Z) (Y := gagam_product X Z) (a2g_prodMap f Z) k
      ((cupProductOf (gagam_product Y Z)).cup h
        (homPullback (X := Y) (Y := gagam_product Y Z)
          (CartesianMonoidalCategory.fst Y Z) u b)
        (homPullback (X := Z) (Y := gagam_product Y Z)
          (CartesianMonoidalCategory.snd Y Z) v c)) =
      (cupProductOf (gagam_product X Z)).cup h
        (homPullback (X := X) (Y := gagam_product X Z)
          (CartesianMonoidalCategory.fst X Z) u (homPullback f u b))
        (homPullback (X := Z) (Y := gagam_product X Z)
          (CartesianMonoidalCategory.snd X Z) v c) := by
  have hf : a2g_prodMap f Z ≫ CartesianMonoidalCategory.fst Y Z =
      CartesianMonoidalCategory.fst X Z ≫ f := by
    apply (Over.forget (Spec ↧ℂ)).map_injective
    exact a2g_prodMap_fst f
  have hs : a2g_prodMap f Z ≫ CartesianMonoidalCategory.snd Y Z =
      CartesianMonoidalCategory.snd X Z := by
    apply (Over.forget (Spec ↧ℂ)).map_injective
    exact a2g_prodMap_snd f
  rw [spec_homPullback_cup (X := gagam_product Y Z) (Y := gagam_product X Z)
    (a2g_prodMap f Z) h]
  have hfb : homPullback (X := gagam_product Y Z) (Y := gagam_product X Z)
      (a2g_prodMap f Z) u
      (homPullback (X := Y) (Y := gagam_product Y Z)
        (CartesianMonoidalCategory.fst Y Z) u b) =
      homPullback (X := X) (Y := gagam_product X Z)
        (CartesianMonoidalCategory.fst X Z) u (homPullback f u b) := by
    rw [← LinearMap.comp_apply, ← spec_homPullback_comp (X := Y)
      (Y := gagam_product Y Z) (Z := gagam_product X Z)
      (a2g_prodMap f Z) (CartesianMonoidalCategory.fst Y Z) u, hf]
    exact LinearMap.congr_fun (spec_homPullback_comp (X := Y) (Y := X)
      (Z := gagam_product X Z) (CartesianMonoidalCategory.fst X Z) f u) b
  have hsc : homPullback (X := gagam_product Y Z) (Y := gagam_product X Z)
      (a2g_prodMap f Z) v
      (homPullback (X := Z) (Y := gagam_product Y Z)
        (CartesianMonoidalCategory.snd Y Z) v c) =
      homPullback (X := Z) (Y := gagam_product X Z)
        (CartesianMonoidalCategory.snd X Z) v c := by
    rw [← LinearMap.comp_apply, ← spec_homPullback_comp (X := Z)
      (Y := gagam_product Y Z) (Z := gagam_product X Z)
      (a2g_prodMap f Z) (CartesianMonoidalCategory.snd Y Z) v, hs]
  exact congrArg₂ (fun b c => (cupProductOf (gagam_product X Z)).cup h b c) hfb hsc

end HodgeLean.Foundations.Motives
