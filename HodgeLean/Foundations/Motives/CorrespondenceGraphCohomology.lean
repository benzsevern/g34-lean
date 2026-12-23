module

public import HodgeLean.Foundations.Motives.CorrespondenceGraphRealization

@[expose] public section

/-! # Cohomological action of graphs
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- A graph acts by integration along its original morphism. -/
theorem cohomAction_graph (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (f : X ⟶ Y)
    (p q : ℕ) (hp : p ≤ nX) (hq : q ≤ nY) (hd : p + nY = q + nX)
    (a : HQ X (2 * p)) :
    cohomAction X Y nX nY p q nY hq (by omega)
        (cycleQuotient _ (a2_graphCorr f)) a = gysin f nX nY p q hq hd a := by
  have hprod := correspondence_product_dimension X Y nX nY hX hY
  unfold cohomAction
  rw [realize_graph X Y nX nY hX hY f,
    cup_integration_unit (a2_graph f) nX (nX + nY) nY p hprod (by omega) (by omega)]
  rw [← integration_comp (a2_graph f) (CartesianMonoidalCategory.snd X Y)
    nX (nX + nY) nY p (p + nY) q hprod hY (by omega) hq (by omega) (by omega)]
  have hfst : a2_graph f ≫ CartesianMonoidalCategory.fst X Y = 𝟙 X :=
    CartesianMonoidalCategory.lift_fst _ _
  have hsnd : a2_graph f ≫ CartesianMonoidalCategory.snd X Y = f :=
    CartesianMonoidalCategory.lift_snd _ _
  have ht : homPullback (a2_graph f) (2 * p)
      (homPullback (X := X) (Y := gagam_product X Y) (CartesianMonoidalCategory.fst X Y) (2 * p) a) = a := by
    have hc := spec_homPullback_comp (X := X) (Y := gagam_product X Y) (Z := X)
      (a2_graph f) (CartesianMonoidalCategory.fst X Y) (2 * p)
    have he := congrArg (fun L : HQ X (2 * p) →ₗ[ℚ] HQ X (2 * p) => L a) hc
    rw [hfst, spec_homPullback_id, LinearMap.id_apply, LinearMap.comp_apply] at he
    exact he.symm
  rw [hsnd, ht]

/-- A transposed graph acts by pullback, without a flatness requirement on cohomology. -/
theorem cohomAction_tgraph (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (f : X ⟶ Y)
    (p : ℕ) (hp : p ≤ nX) (b : HQ Y (2 * p)) :
    cohomAction Y X nY nX p p nY hp (by omega)
        (cycleQuotient _ (a2_transpose (a2_graphCorr f))) b = homPullback f (2 * p) b := by
  have hprod := correspondence_product_dimension Y X nY nX hY hX
  unfold cohomAction
  rw [realize_tgraph X Y nX nY hX hY f,
    cup_integration_unit (a2_graph f ≫ a2_swap X Y) nX (nY + nX) nY p hprod
      (by omega) (by omega)]
  rw [← integration_comp (a2_graph f ≫ a2_swap X Y) (CartesianMonoidalCategory.snd Y X)
    nX (nY + nX) nX p (p + nY) p hprod hX (by omega) hp (by omega) (by omega)]
  have hfst : (a2_graph f ≫ a2_swap X Y) ≫ CartesianMonoidalCategory.fst Y X = f := by
    apply (Over.forget (Spec ↧ℂ)).map_injective
    exact a2g_tgraph_fst f
  have hsnd : (a2_graph f ≫ a2_swap X Y) ≫ CartesianMonoidalCategory.snd Y X = 𝟙 X := by
    apply (Over.forget (Spec ↧ℂ)).map_injective
    exact a2g_tgraph_snd f
  have ht : homPullback (a2_graph f ≫ a2_swap X Y) (2 * p)
      (homPullback (X := Y) (Y := gagam_product Y X) (CartesianMonoidalCategory.fst Y X) (2 * p) b) = homPullback f (2 * p) b := by
    have hc := spec_homPullback_comp (X := Y) (Y := gagam_product Y X) (Z := X)
      (a2_graph f ≫ a2_swap X Y) (CartesianMonoidalCategory.fst Y X) (2 * p)
    have he := congrArg (fun L : HQ Y (2 * p) →ₗ[ℚ] HQ X (2 * p) => L b) hc
    rw [hfst, LinearMap.comp_apply] at he
    exact he.symm
  rw [hsnd, ht, integration_id X nX p hX hp]

end HodgeLean.Foundations.Motives
