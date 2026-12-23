module

public import HodgeLean.Foundations.Motives.CorrespondenceProjectiveProductTraceIntegration
public import HodgeLean.Foundations.Motives.CorrespondenceProductTraceDegreeSupportVanishing

@[expose] public section

/-! # Original projection integration vanishes below target-support codimension
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The retained adjoint projection integration annihilates every actual
relative product class supported above a target cycle of larger codimension.
Source: Fulton, Intersection Theory, §19.1; Hatcher, Algebraic Topology, §3.3. -/
theorem projection_integration_eq_zero_of_cycle_support (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY q c : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (hq : q ≤ nY)
    (γ : AlgebraicCycle Y.left ℚ)
    (hc : ∀ ξ ∈ γ.support, (c : ℕ∞) ≤ Order.coheight ξ) (hqc : q < c)
    (T : Set (ComplexPoint X × ComplexPoint Y))
    (hT : ∀ x ∈ T, x.2 ∈ a3b4_cycleSupport Y.hom γ)
    (β : RelativeCohomology ℚ
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint X × ComplexPoint Y)) Tᶜ)
      (2 * (nX + q))) :
    gysin (X := gagam_product X Y) (Y := Y)
      (CartesianMonoidalCategory.snd X Y) (nX + nY) nY (nX + q) q hq (by omega)
      ((productSingularComparison X Y (2 * (nX + q))).symm
        (relativeCohomologyToAbsolute ℚ
          (TopPair.ofSubset (X := TopCat.of (ComplexPoint X × ComplexPoint Y)) Tᶜ)
          (2 * (nX + q)) β)) = 0 := by
  rw [← projectiveProductTrace_eq_projection_integration X Y nX nY q hX hY hq]
  unfold projectiveProductTrace
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact (congrArg (fun a => (cupComparison Y (2 * q)).symm a)
    (singularProductTraceDegree_cycleSupport_zero (TopCat.of (ComplexPoint X))
      _ Y (2 * nX) (2 * q) (2 * (nX + q)) _ _ γ c hc (by omega) T hT β)).trans
        (map_zero _)

end HodgeLean.Foundations.Motives
