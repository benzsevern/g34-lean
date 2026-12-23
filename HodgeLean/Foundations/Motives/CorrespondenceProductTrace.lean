module

public import HodgeLean.Foundations.Motives.CorrespondenceProjection
public import HodgeLean.Foundations.Motives.CorrespondenceProductNormalization
public import HodgeLean.Foundations.Motives.CorrespondenceTopSpan
public import HodgeLean.Foundations.Motives.CorrespondenceSmoothPullbackRealization
public import HodgeLean.Foundations.Motives.CorrespondenceChowProductRealization
public import HodgeLean.Foundations.Motives.CorrespondenceTopPushforward

@[expose] public section

/-! # Normalized traces and products of top classes
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- The class pushed from a complex point has normalized top trace one. -/
theorem trace_point_push (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (nX : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (x : Over.mk (𝟙 (Spec ↧ℂ)) ⟶ X) :
    trace X nX (realize X nX
      (push (Over.mk (𝟙 (Spec ↧ℂ))) X x (cycleQuotient _ (a3i_fundamental _)))) = 1 := by
  let pt : Over (Spec ↧ℂ) := Over.mk (𝟙 (Spec ↧ℂ))
  have hpt : TopologicalSpace.dim pt.left = 0 := by
    haveI : SmoothOfRelativeDimension 0 pt.hom := by
      change SmoothOfRelativeDimension 0 (𝟙 (Spec ↧ℂ))
      infer_instance
    exact SmoothOfRelativeDimension.dim_eq pt.hom 0
  haveI : IsProper x.left := proper_of_projective_over x
  rw [proper_realize_top 0 nX hpt hX x _ (fundamental_cycle_mem_piece pt),
    realize_fundamental_cycle, trace_gysin_top 0 nX hX x]
  have h := trace_point_normalization pt 0 hpt
    (genericPoint pt.left) (coheight_genericPoint pt.left)
  rw [cycleComponentSheafClass_generic] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The normalized point cylinder pairs with a top class by the target trace. -/
theorem trace_point_projectionCup (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY)
    (x : Over.mk (𝟙 (Spec ↧ℂ)) ⟶ X)
    (b : a3i_ChowTotal Y.left) (hb : b ∈ chowPiece Y.left (nY : ℤ)) :
    trace (gagam_product X Y) (nX + nY)
      ((cupProductOf (gagam_product X Y)).cup (by omega)
        (homPullback (X := X) (Y := gagam_product X Y)
          (CartesianMonoidalCategory.fst X Y) (2 * nX)
          (realize X nX (push (Over.mk (𝟙 (Spec ↧ℂ))) X x
            (cycleQuotient _ (a3i_fundamental _)))))
        (homPullback (X := Y) (Y := gagam_product X Y)
          (CartesianMonoidalCategory.snd X Y) (2 * nY) (realize Y nY b))) =
      trace Y nY (realize Y nY b) := by
  let pt : Over (Spec ↧ℂ) := Over.mk (𝟙 (Spec ↧ℂ))
  let A := push pt X x (cycleQuotient pt.left (a3i_fundamental pt.left))
  let F : gagam_product X Y ⟶ X := CartesianMonoidalCategory.fst X Y
  let S : gagam_product X Y ⟶ Y := CartesianMonoidalCategory.snd X Y
  haveI : IsProper x.left := proper_of_projective_over x
  haveI : IsProper S.left := by
    change IsProper (Limits.pullback.snd X.hom Y.hom)
    infer_instance
  haveI : Smooth F.left := by
    change Smooth (Limits.pullback.fst X.hom Y.hom)
    infer_instance
  haveI : Smooth S.left := by
    change Smooth (Limits.pullback.snd X.hom Y.hom)
    infer_instance
  have hpt : TopologicalSpace.dim pt.left = 0 := by
    haveI : SmoothOfRelativeDimension 0 pt.hom := by
      change SmoothOfRelativeDimension 0 (𝟙 (Spec ↧ℂ))
      infer_instance
    exact SmoothOfRelativeDimension.dim_eq pt.hom 0
  have hA : A ∈ chowPiece X.left (nX : ℤ) :=
    push_mem_piece pt X 0 nX 0 nX hpt hX (by omega) (by omega) (by omega)
      x _ (fundamental_cycle_mem_piece pt)
  have hprod := correspondence_product_dimension X Y nX nY hX hY
  have hmul := chow_product_realization (gagam_product X Y)
    (nX + nY) nX nY hprod (by omega)
    (flat (gagam_product X Y) X F A) (flat (gagam_product X Y) Y S b)
    (flat_mem_piece F nX A hA) (flat_mem_piece S nY b hb)
  have hpush := proper_realize_top (nX + nY) nY hprod hY S _ hmul.1
  have htrace := congrArg (trace Y nY) hpush
  rw [trace_gysin_top (nX + nY) nY hY S] at htrace
  rw [realize_smooth_flat_pullback F nX A hA, realize_smooth_flat_pullback S nY b hb] at hmul
  change trace (gagam_product X Y) (nX + nY) _ = _
  rw [← hmul.2, ← htrace, chow_projection_formula_total S]
  have hcyl := push_point_cylinder X Y nX nY hX hY x
  change push (gagam_product X Y) Y S (flat (gagam_product X Y) X F A) = _ at hcyl
  rw [hcyl, chowMul_realize_zero_left Y nY _ b (fundamental_cycle_mem_piece Y), realize_fundamental_cycle]
  exact congrArg (trace Y nY) ((cupProductOf Y).one_cup (realize Y nY b))

set_option backward.isDefEq.respectTransparency false in
/-- Normalized trace is multiplicative on external products of top classes. -/
theorem trace_projectionCup_top (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY)
    (a : HQ X (2 * nX)) (b : HQ Y (2 * nY)) :
    trace (gagam_product X Y) (nX + nY)
      ((cupProductOf (gagam_product X Y)).cup (by omega)
        (homPullback (X := X) (Y := gagam_product X Y)
          (CartesianMonoidalCategory.fst X Y) (2 * nX) a)
        (homPullback (X := Y) (Y := gagam_product X Y)
          (CartesianMonoidalCategory.snd X Y) (2 * nY) b)) =
      trace X nX a * trace Y nY b := by
  classical
  letI := HodgeLean.Foundations.pathConnectedSpace_complexPoint X
  obtain ⟨x⟩ := (inferInstance : Nonempty (ComplexPoint X))
  let a0 : HQ X (2 * nX) := realize X nX
    (push (Over.mk (𝟙 (Spec ↧ℂ))) X x (cycleQuotient _ (a3i_fundamental _)))
  have hnorm : trace X nX a0 = 1 := trace_point_push X nX hX x
  have ha : a = trace X nX a • a0 := by
    apply trace_injective X nX hX
    rw [map_smul, hnorm, smul_eq_mul, mul_one]
  have hb : b ∈ Set.range (fun c : chowPiece Y.left (nY : ℤ) => realize Y nY c.val) := by
    rw [realize_range_top Y nY hY, algebraicCycleClassSpan_top_eq_top Y nY hY]
    trivial
  obtain ⟨c, hc⟩ := hb
  change realize Y nY c.val = b at hc
  have hpoint := trace_point_projectionCup X Y nX nY hX hY x c.val c.property
  rw [hc] at hpoint
  calc
    _ = trace X nX a • trace (gagam_product X Y) (nX + nY)
        ((cupProductOf (gagam_product X Y)).cup (by omega)
          (homPullback (X := X) (Y := gagam_product X Y)
            (CartesianMonoidalCategory.fst X Y) (2 * nX) a0)
          (homPullback (X := Y) (Y := gagam_product X Y)
            (CartesianMonoidalCategory.snd X Y) (2 * nY) b)) := by
      conv_lhs => rw [ha]
      rw [map_smul, map_smul, LinearMap.smul_apply, map_smul]
    _ = _ := congrArg (fun r : ℚ => trace X nX a * r) hpoint

end HodgeLean.Foundations.Motives
