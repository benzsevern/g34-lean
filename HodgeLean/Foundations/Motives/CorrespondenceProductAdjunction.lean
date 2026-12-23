module

public import HodgeLean.Foundations.Motives.CorrespondenceProductPullback

@[expose] public section

/-! # Adjoint integration after taking a product
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Integration along a product morphism commutes with pullback from the first factor. -/
theorem integration_prodMap_first {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) (Z : Over (Spec ↧ℂ))
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (nX nY nZ p q : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (hZ : TopologicalSpace.dim Z.left = nZ)
    (hq : q ≤ nY) (hd : p + nY = q + nX) (a : HQ X (2 * p)) :
    gysin (X := gagam_product X Z) (Y := gagam_product Y Z)
      (a2g_prodMap f Z) (nX + nZ) (nY + nZ) p q (by omega) (by omega)
      (homPullback (X := X) (Y := gagam_product X Z)
        (CartesianMonoidalCategory.fst X Z) (2 * p) a) =
    homPullback (X := Y) (Y := gagam_product Y Z)
      (CartesianMonoidalCategory.fst Y Z) (2 * q) (gysin f nX nY p q hq hd a) := by
  symm
  apply integration_eq_of_pairing _ (nX + nZ) (nY + nZ) p q
    (correspondence_product_dimension Y Z nY nZ hY hZ) (by omega) (by omega)
  intro test
  let l : HQ (gagam_product Y Z) (2 * (nY + nZ - q)) →ₗ[ℚ] ℚ :=
    (trace (gagam_product Y Z) (nY + nZ)).comp
      ((cupProductOf (gagam_product Y Z)).cup (by omega)
        (homPullback (X := Y) (Y := gagam_product Y Z)
          (CartesianMonoidalCategory.fst Y Z) (2 * q) (gysin f nX nY p q hq hd a)))
  let r : HQ (gagam_product Y Z) (2 * (nY + nZ - q)) →ₗ[ℚ] ℚ :=
    (trace (gagam_product X Z) (nX + nZ)).comp
      (((cupProductOf (gagam_product X Z)).cup (by omega)
        (homPullback (X := X) (Y := gagam_product X Z)
          (CartesianMonoidalCategory.fst X Z) (2 * p) a)).comp
        (homPullback (X := gagam_product Y Z) (Y := gagam_product X Z)
          (a2g_prodMap f Z) (2 * (nY + nZ - q))))
  change l test = r test
  apply productCohomology_induction Y Z (2 * (nY + nZ - q))
    (fun c => l c = r c) (by rw [map_zero, map_zero])
    (fun b c hb hc => by rw [map_add, map_add, hb, hc]) ?_ test
  intro u v huv b c
  change trace (gagam_product Y Z) (nY + nZ) _ =
    trace (gagam_product X Z) (nX + nZ) _
  simp only [LinearMap.comp_apply]
  rw [prodMap_pullback_projectionCup f Z u v _ huv b c]
  by_cases hv : v = 2 * nZ
  · subst v
    have hu : u = 2 * (nY - q) := by omega
    subst u
    rw [projectionCup_first_mul Y Z (2 * q) (2 * (nY - q)) (2 * nZ)
      _ (2 * nY) _ huv (by omega) (by omega),
      projectionCup_first_mul X Z (2 * p) (2 * (nY - q)) (2 * nZ)
      _ (2 * nX) _ huv (by omega) (by omega)]
    have hp : p + (nY - q) = nX := by omega
    have hq' : q + (nY - q) = nY := by omega
    have htY := trace_projectionCup_top Y Z nY nZ hY hZ
      ((cupProductOf Y).cup (by omega) (gysin f nX nY p q hq hd a) b) c
    have htX := trace_projectionCup_top X Z nX nZ hX hZ
      ((cupProductOf X).cup (by omega) a (homPullback f (2 * (nY - q)) b)) c
    have hi := integration_pairing f nX nY p q hY hq hd a b
    unfold pairing at hi
    exact htY.trans ((congrArg (fun z => z * trace Z nZ c) hi).trans htX.symm)
  · rw [projectionCup_first_mul Y Z (2 * q) u v _ (2 * q + u) _ huv rfl (by omega),
      projectionCup_first_mul X Z (2 * p) u v _ (2 * p + u) _ huv rfl (by omega)]
    rw [projectionCup_top_eq_zero_of_degree_ne Y Z nY nZ (2 * q + u) v
      hY hZ (by omega) (by omega), map_zero,
      projectionCup_top_eq_zero_of_degree_ne X Z nX nZ (2 * p + u) v
      hX hZ (by omega) (by omega), map_zero]

end HodgeLean.Foundations.Motives
