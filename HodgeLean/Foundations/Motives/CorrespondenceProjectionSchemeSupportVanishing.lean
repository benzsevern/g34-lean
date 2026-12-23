module

public import HodgeLean.Foundations.Motives.CorrespondenceProjectionSupportVanishing
public import HodgeLean.Foundations.Motives.CorrespondenceProductSupportComparison

@[expose] public section

/-! # Original projection integration of actual supported scheme classes
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A scheme-product class with its actual relative representative integrates
to zero when its projected target cycle support has larger codimension.
Source: Fulton, Intersection Theory, §19.1; Hatcher, Algebraic Topology, §3.3. -/
theorem projection_integration_eq_zero_of_supported_scheme_class
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY q r k : ℕ) (hX : dim X.left = nX) (hY : dim Y.left = nY)
    (hq : q ≤ nY) (hr : r = nX + q)
    (γ : AlgebraicCycle Y.left ℚ)
    (hk : ∀ ξ ∈ γ.support, (k : ℕ∞) ≤ Order.coheight ξ) (hqk : q < k)
    (S : Set (ComplexPoint (gagam_product X Y)))
    (hS : ∀ a ∈ S, Point.map (CartesianMonoidalCategory.snd X Y) a ∈
      a3b4_cycleSupport Y.hom γ)
    (c : HQ (gagam_product X Y) (2 * r))
    (β : RelativeCohomology ℚ
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint (gagam_product X Y))) Sᶜ) (2 * r))
    (hβ : relativeCohomologyToAbsolute ℚ
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint (gagam_product X Y))) Sᶜ) (2 * r) β =
        cupComparison (gagam_product X Y) (2 * r) c) :
    gysin (X := gagam_product X Y) (Y := Y) (CartesianMonoidalCategory.snd X Y)
      (nX + nY) nY r q hq (by omega) c = 0 := by
  subst r
  let T := (complexPointProdHomeomorph X Y) '' S
  let β' := relativeCohomologyMap ℚ (2 * (nX + q))
    (productSupportComparisonPair X Y S) β
  have hT : ∀ a ∈ T, a.2 ∈ a3b4_cycleSupport Y.hom γ := by
    rintro _ ⟨a, ha, rfl⟩
    exact hS a ha
  have he := productSupportComparisonPair_absolute X Y S (2 * (nX + q)) β c hβ
  have hc := (congrArg (productSingularComparison X Y (2 * (nX + q))).symm he).trans
    ((productSingularComparison X Y (2 * (nX + q))).symm_apply_apply c)
  have hz := projection_integration_eq_zero_of_cycle_support X Y nX nY q k hX hY hq
    γ hk hqk T hT β'
  exact (congrArg (gysin (X := gagam_product X Y) (Y := Y)
    (CartesianMonoidalCategory.snd X Y) (nX + nY) nY (nX + q) q hq (by omega)) hc).symm.trans hz

end HodgeLean.Foundations.Motives
