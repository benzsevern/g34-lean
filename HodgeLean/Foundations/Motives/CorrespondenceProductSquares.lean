module

public import HodgeLean.Foundations.Motives.CorrespondenceDefs

@[expose] public section

/-! # Product maps and cartesian squares
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Taking a product with a fixed complex scheme respects composition. -/
theorem prodMap_comp {A B C : Over (Spec ↧ℂ)}
    (f : A ⟶ B) (g : B ⟶ C) (W : Over (Spec ↧ℂ)) :
    a2g_prodMap f W ≫ a2g_prodMap g W = a2g_prodMap (f ≫ g) W := by
  unfold a2g_prodMap gagam_product
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd_assoc]

/-- Taking a product with a fixed complex scheme preserves cartesian squares. -/
theorem prodMap_isPullback {A B C D : Over (Spec ↧ℂ)}
    (f : A ⟶ B) (g : A ⟶ C) (h : B ⟶ D) (k : C ⟶ D)
    (hs : IsPullback f.left g.left h.left k.left) (W : Over (Spec ↧ℂ)) :
    IsPullback (a2g_prodMap f W).left (a2g_prodMap g W).left
      (a2g_prodMap h W).left (a2g_prodMap k W).left := by
  have he : f ≫ h = g ≫ k := (Over.forget (Spec ↧ℂ)).map_injective hs.w
  have hc : a2g_prodMap f W ≫ a2g_prodMap h W =
      a2g_prodMap g W ≫ a2g_prodMap k W := by
    rw [prodMap_comp, prodMap_comp, he]
  refine IsPullback.of_right (h₁₂ := a2g_fst B W) (h₂₂ := a2g_fst D W)
    (v₁₃ := h.left) ?_
    (congrArg (fun m : gagam_product A W ⟶ gagam_product D W => m.left) hc)
    (a2g_isPullback_prodMap h)
  have hr := (a2g_isPullback_prodMap g (Z := W)).paste_horiz hs
  simpa only [a2g_prodMap_fst] using hr

/-- A morphism from a projective complex scheme to a separated one is proper. -/
theorem proper_of_projective_over {A B : Over (Spec ↧ℂ)}
    [IsProjective A.hom] [IsSeparated B.hom] (f : A ⟶ B) : IsProper f.left := by
  haveI : IsProper (f.left ≫ B.hom) := by
    rw [Over.w f]
    infer_instance
  exact IsProper.of_comp f.left B.hom

end HodgeLean.Foundations.Motives
