module

public import HodgeLean.Foundations.Motives.CorrespondenceCohomologyPrerequisites
public import HodgeLean.Foundations.Motives.CorrespondenceDegreeZero
public import HodgeLean.Foundations.Motives.CorrespondenceDescent
public import HodgeLean.Foundations.Motives.CorrespondenceIntegrationComposition
public import HodgeLean.Foundations.Motives.CorrespondenceIntegrationProjection
public import HodgeLean.Foundations.Motives.CorrespondenceGraphGrading

@[expose] public section

/-! # Realization of graph cycles by integration of the unit
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- The generic fundamental cycle defines a codimension-zero Chow class. -/
theorem fundamental_mem_piece (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    cycleQuotient X.left (a3i_fundamental X.left) ∈ chowPiece X.left (0 : ℤ) := by
  classical
  simp only [chowPiece, le_refl, ↓reduceIte, Int.toNat_zero]
  refine AddSubgroup.mem_map.mpr ⟨_, ?_, rfl⟩
  intro x hx
  have he : x = genericPoint X.left := by
    by_contra hn
    apply hx
    simp only [a3i_fundamental, Function.locallyFinsuppWithin.single_apply, hn, ite_false]
  subst x
  exact coheight_genericPoint X.left

/-- The literal generic cycle realizes as the cohomological unit. -/
theorem realize_fundamental (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    realize X 0 (cycleQuotient X.left (a3i_fundamental X.left)) = cupUnit X := by
  classical
  rw [realize_representative_degree_zero X (TopologicalSpace.dim X.left) rfl]
  exact (cycleClass_single X 0 (genericPoint X.left) (coheight_genericPoint X.left) 1).trans
    (by rw [one_smul, cycleComponentSheafClass_generic]; rfl)

/-- Pushing the generic fundamental cycle along a graph gives its graph cycle. -/
theorem push_graph_fundamental {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) :
    push X (gagam_product X Y) (a2_graph f)
      (cycleQuotient X.left (a3i_fundamental X.left)) =
        cycleQuotient _ (a2_graphCorr f) := by
  classical
  rw [push_cycleQuotient]
  unfold a3i_fundamental a2_graphCorr
  rw [a1p_pushforward_single,
    (a2g_degree_eq_one_of_retraction (a2_graph f).left (a2g_fst X Y)
      (a2g_graph_fst f) (genericPoint X.left)).1, Nat.cast_one, mul_one]

/-- The graph class is integration of the unit along its embedding. -/
theorem realize_graph (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (f : X ⟶ Y) :
    realize (gagam_product X Y) nY (cycleQuotient _ (a2_graphCorr f)) =
      gysin (a2_graph f) nX (nX + nY) 0 nY (by omega) (by omega) (cupUnit X) := by
  have ht := (proper_pushforward_gysin_aux X (gagam_product X Y)
    nX (nX + nY) 0 nY hX (correspondence_product_dimension X Y nX nY hX hY)
    (by omega) (by omega) (by omega) (a2_graph f)
    _ (fundamental_mem_piece X)).2
  rw [push_graph_fundamental, realize_fundamental] at ht
  exact ht

/-- The transposed graph is the pushforward of the generic fundamental cycle. -/
theorem push_tgraph_fundamental {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) :
    push X (gagam_product Y X) (a2_graph f ≫ a2_swap X Y)
      (cycleQuotient X.left (a3i_fundamental X.left)) =
        cycleQuotient _ (a2_transpose (a2_graphCorr f)) := by
  classical
  rw [push_cycleQuotient, a2g_transpose_graphCorr]
  change cycleQuotient _ (a1p_pushforward (a2g_tgraph f) (a3i_fundamental X.left)) = _
  unfold a3i_fundamental
  rw [a1p_pushforward_single,
    (a2g_degree_eq_one_of_retraction (a2g_tgraph f) (a2g_snd Y X)
      (a2g_tgraph_snd f) (genericPoint X.left)).1, Nat.cast_one, mul_one]

/-- The transposed graph class is integration of the unit along its embedding. -/
theorem realize_tgraph (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (f : X ⟶ Y) :
    realize (gagam_product Y X) nY (cycleQuotient _ (a2_transpose (a2_graphCorr f))) =
      gysin (a2_graph f ≫ a2_swap X Y) nX (nY + nX) 0 nY
        (by omega) (by omega) (cupUnit X) := by
  have ht := (proper_pushforward_gysin_aux X (gagam_product Y X)
    nX (nY + nX) 0 nY hX (correspondence_product_dimension Y X nY nX hY hX)
    (by omega) (by omega) (by omega) (a2_graph f ≫ a2_swap X Y)
    _ (fundamental_mem_piece X)).2
  rw [push_tgraph_fundamental, realize_fundamental] at ht
  exact ht

end HodgeLean.Foundations.Motives
