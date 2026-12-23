module

public import HodgeLean.Foundations.Motives.CorrespondenceDimensions
public import HodgeLean.Adapters.KleimanExpectedCoheight

@[expose] public section

/-! # Codimension of graph correspondences
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- The graph generic point has the codimension of the target dimension. -/
theorem graph_point_coheight (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY : ℕ) (hX : dim X.left = nX) (hY : dim Y.left = nY) (f : X ⟶ Y) :
    Order.coheight ((a2_graph f).left (genericPoint X.left)) = nY := by
  have h := height_add_coheight_eq_dimension (gagam_product X Y)
    ((a2_graph f).left (genericPoint X.left))
  have hheight := height_add_coheight_eq_dimension X (genericPoint X.left)
  rw [coheight_genericPoint, add_zero, hX] at hheight
  rw [hc9k8_height_eq_of_isEmbedding (a2_graph f).left
    (a2_graph f).left.isClosedEmbedding.isEmbedding
    (a2_graph f).left.isClosedEmbedding.isClosed_range, hheight,
    correspondence_product_dimension X Y nX nY hX hY, Nat.cast_add] at h
  exact WithTop.add_left_cancel (ENat.natCast_ne_top nX) h

/-- The literal graph cycle class lies in the target-dimension Chow piece. -/
theorem graphCorr_mem_piece (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY : ℕ) (hX : dim X.left = nX) (hY : dim Y.left = nY) (f : X ⟶ Y) :
    cycleQuotient (gagam_product X Y).left (a2_graphCorr f) ∈
      chowPiece (gagam_product X Y).left (nY : ℤ) := by
  classical
  simp only [chowPiece, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
  refine AddSubgroup.mem_map.mpr ⟨a2_graphCorr f, ?_, rfl⟩
  intro x hx
  have heq : x = (a2_graph f).left (genericPoint X.left) := by
    by_contra hne
    exact hx (by simp only [a2_graphCorr, Function.locallyFinsuppWithin.single_apply,
      hne, ite_false])
  subst x
  exact graph_point_coheight X Y nX nY hX hY f

/-- A graph immersion shifts every point codimension by the target dimension. -/
theorem graph_coheight_apply (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY : ℕ) (hX : dim X.left = nX) (hY : dim Y.left = nY)
    (f : X ⟶ Y) (x : X.left) :
    Order.coheight ((a2_graph f).left x) = Order.coheight x + nY := by
  have hs := height_add_coheight_eq_dimension X x
  rw [hX] at hs
  have hfinite : Order.height x ≠ ⊤ := by
    intro ht
    rw [ht, top_add] at hs
    exact (ENat.natCast_ne_top nX) hs.symm
  have h := height_add_coheight_eq_dimension (gagam_product X Y) ((a2_graph f).left x)
  rw [hc9k8_height_eq_of_isEmbedding (a2_graph f).left
    (a2_graph f).left.isClosedEmbedding.isEmbedding
    (a2_graph f).left.isClosedEmbedding.isClosed_range,
    correspondence_product_dimension X Y nX nY hX hY, Nat.cast_add, ← hs, add_assoc] at h
  exact WithTop.add_left_cancel hfinite h

end HodgeLean.Foundations.Motives
