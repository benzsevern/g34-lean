module

public import HodgeLean.Foundations.Motives.CorrespondenceGraphTranspose

@[expose] public section

/-! # Proper meeting of a flat transposed graph and prime cylinders
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Flatness gives the expected codimension for the transposed graph intersection.
Source: Fulton, Intersection Theory, second edition, §§1.7 and 16.1. -/
theorem tgraph_cylinder_meetProperly (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] (v : Y.left) :
    a3i_MeetProperly (gagam_product Y X).left
      (a2g_tgraph f (genericPoint X.left)) (a2g_genPt (a2g_fst Y X) v) := by
  classical
  let P := gagam_product Y X
  let G : X.left ⟶ P.left := a2g_tgraph f
  letI : QuasiCompact G := by
    dsimp [G, a2g_tgraph]
    infer_instance
  let F : P ⟶ Y := CartesianMonoidalCategory.fst Y X
  letI : Flat F.left := by
    change Flat (Limits.pullback.fst Y.hom X.hom)
    infer_instance
  let q := (Order.coheight v).toNat
  have hv : Order.coheight v = (q : ℕ) :=
    (ENat.coe_toNat (a3m_coheight_ne_top Y.left v)).symm
  have hcyl : Order.coheight (a2g_genPt (a2g_fst Y X) v) = Order.coheight v := by
    have hnonzero : ccm3_flatPullbackPrime F.left v (a2g_genPt (a2g_fst Y X) v) ≠ 0 := by
      change a2g_fundCycle (ccm3_inverseIdeal (a2g_fst Y X) v).subschemeι
        (a2g_genPt (a2g_fst Y X) v) ≠ 0
      rw [a2g_fundCycle_of_isIntegral]
      simpa only [a2g_genPt, Function.locallyFinsuppWithin.single_apply, ↓reduceIte] using
        (one_ne_zero : (1 : ℚ) ≠ 0)
    exact (ccm3_flatPullbackPrime_codimension (X := P) (Z := Y)
      F q v hv _ hnonzero).trans hv.symm
  intro w hw
  let z := (ccm3_primeIdeal P.left (G (genericPoint X.left)) ⊔
    ccm3_primeIdeal P.left (a2g_genPt (a2g_fst Y X) v)).subschemeι w
  have hn : ccm11_intersectionCycle P.left
      (ccm3_primeIdeal P.left (G (genericPoint X.left)))
      (ccm3_primeIdeal P.left (a2g_genPt (a2g_fst Y X) v)) z ≠ 0 := by
    have hcoeff := ccm11_intersectionCycle_coeff P.left _ _ w hw
    obtain ⟨hpos, hfinite⟩ := ccm11_intersectionLength_finite_pos P.left _ _ w hw
    have hnat : (ccm11_intersectionLength P.left
        (ccm3_primeIdeal P.left (G (genericPoint X.left)))
        (ccm3_primeIdeal P.left (a2g_genPt (a2g_fst Y X) v)) w).toNat ≠ 0 := by
      rw [Ne, ENat.toNat_eq_zero, not_or]
      exact ⟨hpos.ne', hfinite.ne⟩
    rw [hcoeff]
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
  have hcodim : Order.coheight t.val = Order.coheight v :=
    (ccm3_flatPullbackPrime_codimension f q v hv t.val ht).trans hv.symm
  have hg := tgraph_coheight_apply X Y (dim X.left) (dim Y.left) rfl rfl f
  change Order.coheight z = Order.coheight (G (genericPoint X.left)) + _
  rw [← t.property]
  change Order.coheight (a2g_tgraph f t.val) =
    Order.coheight (a2g_tgraph f (genericPoint X.left)) + _
  rw [hg t.val, hg (genericPoint X.left), coheight_genericPoint, zero_add, hcyl, hcodim]
  exact add_comm _ _

end HodgeLean.Foundations.Motives
