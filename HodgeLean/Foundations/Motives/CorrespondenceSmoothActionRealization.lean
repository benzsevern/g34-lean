module

public import HodgeLean.Foundations.Motives.CorrespondenceCohomologyPrerequisites
public import HodgeLean.Foundations.Motives.CorrespondenceGraphTranspose
public import HodgeLean.Adapters.CycleClassPullbackSpan

@[expose] public section

/-! # Action realization using smooth product projections
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Smooth Chow pullback realizes as pullback in every codimension. -/
theorem smooth_flat_realization {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Smooth f.left] (p : ℕ) (a : a3i_ChowTotal Y.left)
    (ha : a ∈ chowPiece Y.left (p : ℤ)) :
    realize X p (flat X Y f a) = homPullback f (2 * p) (realize Y p a) := by
  simp only [chowPiece, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] at ha
  obtain ⟨c, hc, rfl⟩ := AddSubgroup.mem_map.mp ha
  rw [flat_cycleQuotient f c, realize_representative_aux, realize_representative_aux]
  exact (ccm6_homPullback_cycleClass f p c hc).symm

/-- The action comparison uses smooth pullback only along the first product projection. -/
theorem action_realization_via_smooth_projection (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q c : ℕ) (hX : dim X.left = nX) (hY : dim Y.left = nY)
    (hq : q ≤ nY) (hd : p + c = q + nX)
    (Γ : a3i_ChowTotal (gagam_product X Y).left)
    (hΓ : Γ ∈ chowPiece (gagam_product X Y).left (c : ℤ))
    (a : a3i_ChowTotal X.left) (ha : a ∈ chowPiece X.left (p : ℤ)) :
    chowAction X Y Γ a ∈ chowPiece Y.left (q : ℤ) ∧
      realize Y q (chowAction X Y Γ a) =
        cohomAction X Y nX nY p q c hq hd Γ (realize X p a) := by
  let f1 : gagam_product X Y ⟶ X := CartesianMonoidalCategory.fst X Y
  let f2 : gagam_product X Y ⟶ Y := CartesianMonoidalCategory.snd X Y
  letI : Smooth f1.left := by
    change Smooth (Limits.pullback.fst X.hom Y.hom)
    infer_instance
  letI : IsProper f2.left := by
    change IsProper (Limits.pullback.snd X.hom Y.hom)
    infer_instance
  have hprod := correspondence_product_dimension X Y nX nY hX hY
  have hflat := flat_mem_piece f1 p a ha
  have hreal := smooth_flat_realization f1 p a ha
  have hmul := chow_multiplication_realization_aux (gagam_product X Y)
    (nX + nY) p c hprod (by omega) (flat (gagam_product X Y) X f1 a) Γ hflat hΓ
  have hpush := proper_pushforward_gysin_aux (gagam_product X Y) Y
    (nX + nY) nY (p + c) q hprod hY (by omega) hq (by omega) f2
    (a3i_chowMul (gagam_product X Y).left (flat (gagam_product X Y) X f1 a) Γ) hmul.1
  constructor
  · exact hpush.1
  · change realize Y q (push (gagam_product X Y) Y f2 _) = _
    rw [hpush.2, hmul.2, hreal]
    rfl

/-- The transposed graph has codimension equal to the original target dimension. -/
theorem tgraph_mem_piece (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY : ℕ) (hX : dim X.left = nX) (hY : dim Y.left = nY) (f : X ⟶ Y) :
    cycleQuotient (gagam_product Y X).left (a2_transpose (a2_graphCorr f)) ∈
      chowPiece (gagam_product Y X).left (nY : ℤ) := by
  classical
  rw [a2g_transpose_graphCorr]
  simp only [chowPiece, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
  refine AddSubgroup.mem_map.mpr ⟨_, ?_, rfl⟩
  apply a3m_single_mem_codimCycles
  have ht := tgraph_coheight_apply X Y nX nY hX hY f (genericPoint X.left)
  simpa only [coheight_genericPoint, zero_add] using ht

end HodgeLean.Foundations.Motives
