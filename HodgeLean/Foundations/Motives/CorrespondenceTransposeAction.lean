module

public import HodgeLean.Foundations.Motives.CorrespondenceTransposeSerre
public import HodgeLean.Foundations.Motives.CorrespondenceDescent

@[expose] public section

/-! # Chow action of flat transposed graphs
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- The transposed graph and a projection inverse image have the expected Serre product.
Source: Fulton, Intersection Theory, second edition, §§1.7 and 16.1. -/
theorem intersect_tgraph_flatPullback (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] (b : AlgebraicCycle Y.left ℚ) :
    a3i_CyclesMeetProperly (gagam_product Y X).left (a2_transpose (a2_graphCorr f))
      (ccm3_flatPullback (a2g_fst Y X) b) ∧
    a3i_intersect (gagam_product Y X).left (a2_transpose (a2_graphCorr f))
      (ccm3_flatPullback (a2g_fst Y X) b) =
      a2_naiveIntersect (gagam_product Y X).left (a2_transpose (a2_graphCorr f))
        (ccm3_flatPullback (a2g_fst Y X) b) := by
  classical
  have hpair (u v : (gagam_product Y X).left)
      (hu : a2_transpose (a2_graphCorr f) u ≠ 0)
      (hv : ccm3_flatPullback (a2g_fst Y X) b v ≠ 0) :
      a3i_MeetProperly (gagam_product Y X).left u v ∧
      a3i_intersectPrime (gagam_product Y X).left u v =
        ccm11_intersectionCycle (gagam_product Y X).left
          (ccm3_primeIdeal _ u) (ccm3_primeIdeal _ v) := by
    have hueq : u = a2g_tgraph f (genericPoint X.left) := by
      by_contra hne
      rw [a2g_transpose_graphCorr] at hu
      exact hu (by simp only [Function.locallyFinsuppWithin.single_apply, hne, ite_false])
    obtain ⟨y, hy⟩ := flat_cylinder_support Y X b v hv
    subst u
    subst v
    exact ⟨tgraph_cylinder_meetProperly X Y f y, tgraph_cylinder_serre_prime X Y f y⟩
  exact ⟨fun u v hu hv => (hpair u v hu hv).1,
    intersect_eq_naive_of_prime_comparison _ _ _ (fun u v hu hv => (hpair u v hu hv).2)⟩

/-- A flat transposed graph acts by the literal representative inverse image. -/
theorem chowAction_tgraph_eq_flat (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] (b : a3i_ChowTotal Y.left) :
    chowAction Y X (cycleQuotient _ (a2_transpose (a2_graphCorr f))) b = flat X Y f b := by
  let p1 : gagam_product Y X ⟶ Y := CartesianMonoidalCategory.fst Y X
  let p2 : gagam_product Y X ⟶ X := CartesianMonoidalCategory.snd Y X
  letI : IsProper p2.left := by
    change IsProper (Limits.pullback.snd Y.hom X.hom)
    infer_instance
  have hp := intersect_tgraph_flatPullback X Y f b.out
  have hprod : a3i_chowMul (gagam_product Y X).left
      (flat (gagam_product Y X) Y p1 b)
      (cycleQuotient _ (a2_transpose (a2_graphCorr f))) =
      cycleQuotient _ (a2_naiveIntersect (gagam_product Y X).left
        (a2_transpose (a2_graphCorr f)) (ccm3_flatPullback (a2g_fst Y X) b.out)) := by
    rw [a3i_chowMul_comm (gagam_product Y X)]
    change a3i_chowMul (gagam_product Y X).left
      (QuotientAddGroup.mk (a2_transpose (a2_graphCorr f)))
      (QuotientAddGroup.mk (ccm3_flatPullback (a2g_fst Y X) b.out)) = _
    rw [a3i_chowMul_mk (gagam_product Y X) _ _ hp.1, hp.2]
    rfl
  change push (gagam_product Y X) X p2 _ = _
  rw [hprod, push_cycleQuotient (X := gagam_product Y X) (Y := X) p2]
  exact congrArg (cycleQuotient X.left) (a2g_naiveCorrAction_transpose_graph f b.out)

end HodgeLean.Foundations.Motives
