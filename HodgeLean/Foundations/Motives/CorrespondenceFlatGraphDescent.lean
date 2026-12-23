module

public import HodgeLean.Foundations.Motives.CorrespondenceProjectionRational
public import HodgeLean.Foundations.Motives.CorrespondenceTransposeAction

@[expose] public section

/-! # Flat rational-equivalence descent through transposed graphs
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Flat inverse image preserves total rational equivalence, by projection and graph intersection.
Source: Fulton, Intersection Theory, second edition, §§1.7, 8.3 and 16.1. -/
theorem flatPullback_ratAll_graph {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] (a : AlgebraicCycle Y.left ℚ) (ha : a ∈ a3i_ratAll Y.left) :
    ccm3_flatPullback f.left a ∈ a3i_ratAll X.left := by
  let P := gagam_product Y X
  let p2 : P ⟶ X := CartesianMonoidalCategory.snd Y X
  letI : IsIntegral P.left := inferInstanceAs (IsIntegral (gagam_product Y X).left)
  letI : Smooth P.hom := inferInstanceAs (Smooth (gagam_product Y X).hom)
  letI : IsProjective P.hom := inferInstanceAs (IsProjective (gagam_product Y X).hom)
  letI : CompactSpace P.left := QuasiCompact.compactSpace_of_compactSpace P.hom
  letI : IsNoetherian P.left := ⟨⟩
  haveI : IsProper p2.left := by
    change IsProper (Limits.pullback.snd Y.hom X.hom)
    infer_instance
  let α := ccm3_flatPullback (a2g_fst Y X) a
  let β := a2_transpose (a2_graphCorr f)
  have hα : α ∈ a3i_ratAll P.left := projection_ratAll X Y a ha
  have hp : a3i_CyclesMeetProperly P.left β α := (intersect_tgraph_flatPullback X Y f a).1
  have hzero : a3i_CyclesMeetProperly P.left 0 β := by
    intro u v hu hv
    exact (hu rfl).elim
  have hr := a3i_intersect_ratEquiv P α 0 β (by simpa only [sub_zero] using hα)
    (IntersectionProductRing.cyclesMeetProperly_symm P.left β α hp) hzero
  rw [a3o_intersect_zero_left, sub_zero] at hr
  rw [a3i_intersect_symm P.left α β] at hr
  have hpush := a3o_pushforward_ratAll p2 _ hr
  have hraw : a1p_pushforward p2.left (a3i_intersect P.left β α) =
      ccm3_flatPullback f.left a := by
    rw [(intersect_tgraph_flatPullback X Y f a).2]
    exact a2g_naiveCorrAction_transpose_graph f a
  rw [hraw] at hpush
  exact hpush

end HodgeLean.Foundations.Motives
