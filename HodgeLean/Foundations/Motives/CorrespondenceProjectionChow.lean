module

public import HodgeLean.Foundations.Motives.CorrespondenceProjectionIntersection
public import HodgeLean.Foundations.Motives.CorrespondenceFlatPrincipal

@[expose] public section

/-! # Multiplicativity of flat inverse images with integral prime fibres
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Moving representatives transfers the raw intersection comparison to Chow multiplication. -/
theorem integral_inverse_chowMul (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] (hf : Function.Surjective f.left)
    [hI : ∀ v : Y.left, IsIntegral (ccm3_inverseIdeal f.left v).subscheme]
    (a b : a3i_ChowTotal Y.left) :
    flat X Y f (a3i_chowMul Y.left a b) =
      a3i_chowMul X.left (flat X Y f a) (flat X Y f b) := by
  obtain ⟨α, hr, hp⟩ := IntersectionProductRing.moving_total Y a.out b.out
  have eα : cycleQuotient Y.left α = a :=
    (QuotientAddGroup.eq_iff_sub_mem.mpr hr).trans (Quotient.out_eq a)
  have eβ : cycleQuotient Y.left b.out = b := Quotient.out_eq b
  have hmul : a3i_chowMul Y.left a b = cycleQuotient Y.left (a3i_intersect Y.left α b.out) := by
    have hm := a3i_chowMul_mk Y α b.out hp
    change a3i_chowMul Y.left (cycleQuotient Y.left α) (cycleQuotient Y.left b.out) =
      cycleQuotient Y.left (a3i_intersect Y.left α b.out) at hm
    rwa [eα, eβ] at hm
  rw [hmul, flat_cycleQuotient]
  have hα : flat X Y f a = cycleQuotient X.left (ccm3_flatPullback f.left α) := by
    have ht := flat_cycleQuotient f α
    rwa [eα] at ht
  have hβ : flat X Y f b = cycleQuotient X.left (ccm3_flatPullback f.left b.out) := by
    rfl
  rw [hα, hβ]
  have hprod := a3i_chowMul_mk X (ccm3_flatPullback f.left α)
    (ccm3_flatPullback f.left b.out) (integral_inverse_cyclesMeetProperly X Y f α b.out hp)
  exact (congrArg (cycleQuotient X.left) (integral_inverse_intersect X Y f hf α b.out)).trans hprod.symm

/-- Pullback along the first product projection preserves Chow multiplication. -/
theorem flat_fst_chowMul (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (a b : a3i_ChowTotal X.left) :
    flat (gagam_product X Y) X (CartesianMonoidalCategory.fst X Y) (a3i_chowMul X.left a b) =
      a3i_chowMul (gagam_product X Y).left
        (flat (gagam_product X Y) X (CartesianMonoidalCategory.fst X Y) a)
        (flat (gagam_product X Y) X (CartesianMonoidalCategory.fst X Y) b) := by
  let F : gagam_product X Y ⟶ X := CartesianMonoidalCategory.fst X Y
  letI : Flat F.left := by
    change Flat (Limits.pullback.fst X.hom Y.hom)
    infer_instance
  letI (v : X.left) : IsIntegral (ccm3_inverseIdeal F.left v).subscheme := by
    change IsIntegral (ccm3_inverseIdeal (a2g_fst X Y) v).subscheme
    infer_instance
  exact integral_inverse_chowMul (gagam_product X Y) X F a2g_fst_surjective a b

/-- Pullback along the last-two-factor projection preserves Chow multiplication. -/
theorem flat_p23_chowMul (X Y Z : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (a b : a3i_ChowTotal (gagam_product Y Z).left) :
    flat (gagam_product (gagam_product X Y) Z) (gagam_product Y Z)
        (a2_p23 X Y Z) (a3i_chowMul (gagam_product Y Z).left a b) =
      a3i_chowMul (gagam_product (gagam_product X Y) Z).left
        (flat (gagam_product (gagam_product X Y) Z) (gagam_product Y Z) (a2_p23 X Y Z) a)
        (flat (gagam_product (gagam_product X Y) Z) (gagam_product Y Z) (a2_p23 X Y Z) b) := by
  let T := gagam_product (gagam_product X Y) Z
  let B := gagam_product Y Z
  let F : T ⟶ B := a2_p23 X Y Z
  letI : Flat F.left := MorphismProperty.of_isPullback
    (a2g_isPullback_p23 (X := X) (Y := Y) (Z := Z)).flip (inferInstance : Flat X.hom)
  letI (v : B.left) : IsIntegral (ccm3_inverseIdeal F.left v).subscheme :=
    a2g_isIntegral_comap (a2g_isPullback_p23 (X := X) (Y := Y) (Z := Z)) (ccm3_primeIdeal _ v)
  have hf : Function.Surjective F.left := by
    intro v
    refine ⟨a2g_genPt F.left v, a3i_flatPullbackPrime_image F v _ ?_⟩
    rw [integral_inverse_flatPullbackPrime]
    simp only [Function.locallyFinsuppWithin.single_apply, ↓reduceIte, ne_eq,
      one_ne_zero, not_false_eq_true]
  exact integral_inverse_chowMul T B F hf a b

/-- Product maps obtained by adjoining a factor to a structural base change preserve Chow multiplication. -/
theorem flat_prodMap_chowMul (A B C W : Over (Spec ↧ℂ))
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [IsIntegral B.left] [Smooth B.hom] [IsProjective B.hom]
    [IsIntegral C.left] [Smooth C.hom] [IsProjective C.hom]
    [IsIntegral W.left] [Smooth W.hom] [IsProjective W.hom]
    (f : A ⟶ B) (q : A.left ⟶ C.left)
    (hs : IsPullback f.left q B.hom C.hom)
    (a b : a3i_ChowTotal (gagam_product B W).left) :
    flat (gagam_product A W) (gagam_product B W) (a2g_prodMap f W)
        (a3i_chowMul (gagam_product B W).left a b) =
      a3i_chowMul (gagam_product A W).left
        (flat (gagam_product A W) (gagam_product B W) (a2g_prodMap f W) a)
        (flat (gagam_product A W) (gagam_product B W) (a2g_prodMap f W) b) := by
  let P := gagam_product A W
  let Q := gagam_product B W
  let F : P ⟶ Q := a2g_prodMap f W
  have hb : IsPullback F.left (a2g_fst A W ≫ q) Q.hom C.hom := by
    have ht := (a2g_isPullback_prodMap f (Z := W)).flip.paste_vert hs
    rw [show a2g_fst B W ≫ B.hom = (gagam_product B W).hom from
      Over.w (CartesianMonoidalCategory.fst B W)] at ht
    exact ht
  letI : Flat F.left := MorphismProperty.of_isPullback hb.flip (inferInstance : Flat C.hom)
  letI (v : Q.left) : IsIntegral (ccm3_inverseIdeal F.left v).subscheme :=
    a2g_isIntegral_comap hb (ccm3_primeIdeal _ v)
  have hf : Function.Surjective F.left := by
    intro v
    refine ⟨a2g_genPt F.left v, a3i_flatPullbackPrime_image F v _ ?_⟩
    rw [integral_inverse_flatPullbackPrime]
    simp only [Function.locallyFinsuppWithin.single_apply, ↓reduceIte, ne_eq,
      one_ne_zero, not_false_eq_true]
  exact integral_inverse_chowMul P Q F hf a b

end HodgeLean.Foundations.Motives
