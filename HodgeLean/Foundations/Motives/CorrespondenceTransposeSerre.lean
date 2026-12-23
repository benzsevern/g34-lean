module

public import HodgeLean.Foundations.Motives.CorrespondenceCylinderLocal

@[expose] public section

/-! # Serre multiplicities along flat transposed graphs
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Serre intersection with a flat transposed graph equals scheme intersection.
Source: Fulton, Intersection Theory, second edition, §§1.7, 16.1 and 20.4. -/
theorem tgraph_cylinder_serre_prime (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] (v : Y.left) :
    a3i_intersectPrime (gagam_product Y X).left
      (a2g_tgraph f (genericPoint X.left)) (a2g_genPt (a2g_fst Y X) v) =
    ccm11_intersectionCycle (gagam_product Y X).left
      (ccm3_primeIdeal _ (a2g_tgraph f (genericPoint X.left)))
      (ccm3_primeIdeal _ (a2g_genPt (a2g_fst Y X) v)) := by
  classical
  let P := gagam_product Y X
  let G := a2g_tgraph f
  haveI : QuasiCompact G := by
    dsimp [G, a2g_tgraph]
    infer_instance
  apply a3i_intersectPrime_eq_intersectionCycle P _ _
    (tgraph_cylinder_meetProperly X Y f v)
  intro w hw
  let z := (ccm3_primeIdeal P.left (G (genericPoint X.left)) ⊔
    ccm3_primeIdeal P.left (a2g_genPt (a2g_fst Y X) v)).subschemeι w
  have hn : ccm11_intersectionCycle P.left
      (ccm3_primeIdeal P.left (G (genericPoint X.left)))
      (ccm3_primeIdeal P.left (a2g_genPt (a2g_fst Y X) v)) z ≠ 0 := by
    have hc := ccm11_intersectionCycle_coeff P.left _ _ w hw
    obtain ⟨hpos, hfinite⟩ := ccm11_intersectionLength_finite_pos P.left _ _ w hw
    have hnat : (ccm11_intersectionLength P.left
        (ccm3_primeIdeal P.left (G (genericPoint X.left)))
        (ccm3_primeIdeal P.left (a2g_genPt (a2g_fst Y X) v)) w).toNat ≠ 0 := by
      rw [Ne, ENat.toNat_eq_zero, not_or]
      exact ⟨hpos.ne', hfinite.ne⟩
    rw [hc]
    exact_mod_cast hnat
  rw [tgraph_cylinder_intersection_pushforward X Y f v] at hn
  have hex : ∃ t : G ⁻¹' {z}, ccm3_flatPullbackPrime f.left v t.val ≠ 0 := by
    by_contra h
    apply hn
    rw [a1p_pushforward_apply, ← finsum_set_coe_eq_finsum_mem]
    apply finsum_eq_zero_of_forall_eq_zero
    intro t
    have ht : ccm3_flatPullbackPrime f.left v t.val = 0 := by
      by_contra ht
      exact h ⟨t, ht⟩
    rw [ht, zero_mul]
  obtain ⟨t, ht⟩ := hex
  have hfv : f.left t.val = v := a3i_flatPullbackPrime_image f v t.val ht
  have hz : a2g_fst Y X z = v := by
    rw [← t.property]
    exact (congrArg (fun k : X.left ⟶ Y.left => k t.val) (a2g_tgraph_fst f)).trans hfv
  constructor
  · change a3i_IsCMQuotient (a3i_stalkIdeal P.left z (G (genericPoint X.left)))
    rw [← t.property]
    exact embedded_smooth_stalk_isCMQuotient X P.left G t.val
  · let J := ccm3_inverseIdeal (a2g_fst Y X) v
    have hmem : z ∈ J.support := by
      change z ∈ ((ccm3_primeIdeal Y.left v).comap (a2g_fst Y X)).support
      rw [Scheme.IdealSheafData.support_comap]
      change a2g_fst Y X z ∈ (ccm3_primeIdeal Y.left v).support
      change a2g_fst Y X z ∈
        ((Scheme.IdealSheafData.vanishingIdeal
          ⟨closure ({v} : Set Y.left), isClosed_closure⟩).support : Set Y.left)
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal, hz]
      exact subset_closure (Set.mem_singleton v)
    obtain ⟨u, hu⟩ := J.range_subschemeι.symm.subset hmem
    have h := cylinder_stalk_isCMQuotient X Y v u (hu ▸ hz)
    rw [hu] at h
    exact h

end HodgeLean.Foundations.Motives
