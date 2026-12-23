module

public import HodgeLean.Foundations.Motives.CorrespondenceFlatDegreeZero
public import HodgeLean.Foundations.Motives.CorrespondenceFundamentalCycleRealization
public import HodgeLean.Foundations.Motives.CorrespondenceTotalBaseChange
public import HodgeLean.Foundations.Motives.CorrespondenceFunctoriality
public import HodgeLean.Foundations.Motives.CorrespondenceProductSquares

@[expose] public section

/-! # Fundamental classes in product normalization
-/

noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- An isomorphism pushes the integral fundamental Chow class to the fundamental class. -/
theorem push_fundamental_of_isIso {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [IsIso f] :
    push X Y f (cycleQuotient X.left (a3i_fundamental X.left)) =
      cycleQuotient Y.left (a3i_fundamental Y.left) := by
  classical
  haveI : IsIso f.left := (Over.forget _).map_isIso f
  rw [push_cycleQuotient]
  unfold a3i_fundamental
  rw [a1p_pushforward_single,
    (a2g_degree_eq_one_of_retraction f.left (inv f.left)
      (IsIso.hom_inv_id f.left) (genericPoint X.left)).1,
    Nat.cast_one, mul_one,
    genericPoint_map_of_surjective f.left f.left.homeomorph.surjective]

set_option backward.isDefEq.respectTransparency false in
/-- A point cylinder has degree one over the other product factor. -/
theorem push_point_cylinder (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY)
    (x : Over.mk (𝟙 (Spec ↧ℂ)) ⟶ X) :
    push (gagam_product X Y) Y (CartesianMonoidalCategory.snd X Y)
      (flat (gagam_product X Y) X (CartesianMonoidalCategory.fst X Y)
        (push (Over.mk (𝟙 (Spec ↧ℂ))) X x
          (cycleQuotient _ (a3i_fundamental _)))) =
      cycleQuotient Y.left (a3i_fundamental Y.left) := by
  let pt : Over (Spec ↧ℂ) := Over.mk (𝟙 (Spec ↧ℂ))
  let F : gagam_product X Y ⟶ X := CartesianMonoidalCategory.fst X Y
  let G : gagam_product pt Y ⟶ pt := CartesianMonoidalCategory.fst pt Y
  let m : gagam_product pt Y ⟶ gagam_product X Y := a2g_prodMap x Y
  let q : gagam_product pt Y ⟶ Y := CartesianMonoidalCategory.snd pt Y
  haveI : IsProper x.left := proper_of_projective_over x
  haveI : IsProper m.left := proper_of_projective_over m
  haveI : IsProper (CartesianMonoidalCategory.snd X Y).left := by
    change IsProper (Limits.pullback.snd X.hom Y.hom)
    infer_instance
  haveI : Flat F.left := by
    change Flat (Limits.pullback.fst X.hom Y.hom)
    infer_instance
  haveI : Flat G.left := by
    change Flat (Limits.pullback.fst pt.hom Y.hom)
    infer_instance
  haveI : IsIso q := by
    change IsIso (CartesianMonoidalCategory.snd (𝟙_ (Over (Spec ↧ℂ))) Y)
    rw [← CartesianMonoidalCategory.leftUnitor_hom]
    infer_instance
  have hpt : TopologicalSpace.dim pt.left = 0 := by
    haveI : SmoothOfRelativeDimension 0 pt.hom := by
      change SmoothOfRelativeDimension 0 (𝟙 (Spec ↧ℂ))
      infer_instance
    exact SmoothOfRelativeDimension.dim_eq pt.hom 0
  have hptY : TopologicalSpace.dim (gagam_product pt Y).left = nY := by
    simpa only [Nat.zero_add] using correspondence_product_dimension pt Y 0 nY hpt hY
  have hXY := correspondence_product_dimension X Y nX nY hX hY
  have hbase := flat_base_change_total 0 nX nY (nX + nY)
    hpt hX hptY hXY (by omega) (by omega) (by omega)
    x F G m (a2g_isPullback_prodMap x (Z := Y))
    (cycleQuotient pt.left (a3i_fundamental pt.left))
  have hflat : flat (gagam_product pt Y) pt G
      (cycleQuotient pt.left (a3i_fundamental pt.left)) =
      cycleQuotient (gagam_product pt Y).left (a3i_fundamental (gagam_product pt Y).left) := by
    rw [flat_cycleQuotient]
    exact congrArg (cycleQuotient _) (flatPullback_generic_single G)
  change push (gagam_product X Y) Y (CartesianMonoidalCategory.snd X Y) _ = _
  rw [hbase, ← push_comp]
  have hm : m ≫ CartesianMonoidalCategory.snd X Y = q := CartesianMonoidalCategory.lift_snd _ _
  simp only [hm, hflat]
  exact push_fundamental_of_isIso q

end HodgeLean.Foundations.Motives
