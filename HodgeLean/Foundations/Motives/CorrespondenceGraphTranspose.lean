module

public import HodgeLean.Foundations.Motives.CorrespondenceGraphLocal

@[expose] public section

/-! # Scheme intersections of transposed graphs
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- A transposed graph meets a prime cylinder in the embedded inverse-image scheme,
including all its generic multiplicities.
Source: Fulton, Intersection Theory, second edition, §§1.5, 1.7 and 16.1. -/
theorem tgraph_cylinder_intersectionCycle (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) (y : Y.left) :
    ccm11_intersectionCycle (gagam_product Y X).left
      (ccm3_primeIdeal (gagam_product Y X).left (a2g_tgraph f (genericPoint X.left)))
      (ccm3_primeIdeal (gagam_product Y X).left (a2g_genPt (a2g_fst Y X) y)) =
      a2g_fundCycle ((ccm3_inverseIdeal f.left y).subschemeι ≫ a2g_tgraph f) := by
  rw [← a2g_ker_eq_primeIdeal (a2g_tgraph f), a2g_genPt, ← a2g_eq_primeIdeal,
    a2g_intersectionCycle_ker, a2g_tgraph_fst]

namespace CorrespondenceGraphTranspose

/-- A transposed graph is quasi-compact, using its explicit graph and swap factors. -/
theorem tgraph_quasiCompact (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) : QuasiCompact (a2g_tgraph f) := by
  unfold a2g_tgraph
  infer_instance

end CorrespondenceGraphTranspose
open CorrespondenceGraphTranspose

attribute [local instance] tgraph_quasiCompact

/-- The same intersection is the cycle pushforward of the literal inverse-image cycle.
Source: Fulton, Intersection Theory, second edition, §§1.5, 1.7 and 16.1. -/
theorem tgraph_cylinder_intersection_pushforward (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) (y : Y.left) :
    ccm11_intersectionCycle (gagam_product Y X).left
      (ccm3_primeIdeal (gagam_product Y X).left (a2g_tgraph f (genericPoint X.left)))
      (ccm3_primeIdeal (gagam_product Y X).left (a2g_genPt (a2g_fst Y X) y)) =
      a1p_pushforward (a2g_tgraph f) (ccm3_flatPullbackPrime f.left y) := by
  rw [tgraph_cylinder_intersectionCycle X Y f y]
  let I := ccm3_inverseIdeal f.left y
  have : NoetherianSpace I.subscheme := a2g_subscheme_noetherianSpace I
  symm
  exact a2g_pushforward_fundCycle I.subschemeι (a2g_tgraph f) (fun z _ =>
    (a2g_degree_eq_one_of_retraction (a2g_tgraph f) (a2g_snd Y X)
      (a2g_tgraph_snd f) (I.subschemeι z)).1)

/-- A transposed graph shifts point codimension by the dimension of its target factor. -/
theorem tgraph_coheight_apply (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY : ℕ) (hX : dim X.left = nX) (hY : dim Y.left = nY)
    (f : X ⟶ Y) (x : X.left) :
    Order.coheight (a2g_tgraph f x) = Order.coheight x + nY := by
  have hs := height_add_coheight_eq_dimension X x
  rw [hX] at hs
  have hfinite : Order.height x ≠ ⊤ := by
    intro ht
    rw [ht, top_add] at hs
    exact (ENat.natCast_ne_top nX) hs.symm
  have h := height_add_coheight_eq_dimension (gagam_product Y X) (a2g_tgraph f x)
  rw [hc9k8_height_eq_of_isEmbedding (a2g_tgraph f)
    (a2g_tgraph f).isClosedEmbedding.isEmbedding
    (a2g_tgraph f).isClosedEmbedding.isClosed_range,
    correspondence_product_dimension Y X nY nX hY hX, Nat.cast_add,
    add_comm (nY : ℕ∞) (nX : ℕ∞), ← hs, add_assoc] at h
  exact WithTop.add_left_cancel hfinite h

end HodgeLean.Foundations.Motives
