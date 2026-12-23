module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalSupportedTraceDegree
public import HodgeLean.Foundations.Motives.CorrespondenceProductSupportComparisonPair
public import HodgeLean.Foundations.Motives.CorrespondencePrimePushGeometry
public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalProjectionChecks
public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalCrossLocalOrientation
public import HodgeLean.Foundations.Motives.CorrespondencePrimeFlattenedChartCap
public import HodgeLean.Adapters.NormalConeB4aGysinTransverseSum
public import HodgeLean.Foundations.Motives.CorrespondenceProjectionPositiveCap
public import HodgeLean.Foundations.Motives.CorrespondenceProjectionZeroCap

@[expose] public section

/-! # Degree comparison for canonical supported projection traces
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The local degree comparison retains the specified prime coclass and the
original canonical top-cycle cross disk. The finite transverse sheet sum has
the original residue degree as coefficient.
Source: Fulton, Intersection Theory, §§7.1, 8.2; Griffiths--Harris, §0.4. -/
theorem canonical_prime_projection_local_degree_aux
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY q : ℕ) (hX : dim X.left = nX) (hY : dim Y.left = nY)
    (hnX : 0 < nX) (hq : q ≤ nY)
    (w : (gagam_product X Y).left) (hw : Order.coheight w = nX + q)
    (hdeg : a1p_degree (CartesianMonoidalCategory.snd X Y).left w ≠ 0)
    :
    let P := gagam_product X Y
    let γ : AlgebraicCycle P.left ℚ := Function.locallyFinsuppWithin.single w 1
    let SΓ := a3b4_cycleSupport P.hom γ
    let T := (complexPointProdHomeomorph X Y) '' SΓ
    let S := a3b4_cycleSupport Y.hom (Function.locallyFinsuppWithin.single
      ((CartesianMonoidalCategory.snd X Y).left w) (1 : ℚ))
    ∀ (δ : RelativeCohomology ℚ
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint P)) SΓᶜ) (2 * (nX + q))),
      a3b4_IsCycleClass P.hom γ (nX + q) δ →
      ∀ (hTS : ∀ a ∈ T, a.2 ∈ S),
      ∀ (x : ComplexPoint Y), x ∈ cycleComponentSmoothSupportAmbientOpen Y ((CartesianMonoidalCategory.snd X Y).left w) →
      ∀ (hxS : x ∈ a3b4_cycleSupport Y.hom
        (Function.locallyFinsuppWithin.single ((CartesianMonoidalCategory.snd X Y).left w) (1 : ℚ))),
      ∀ (e : OpenPartialHomeomorph (ComplexPoint Y)
          ((Fin (nY - q) → ℂ) × (Fin q → ℂ)))
        (hx : x ∈ e.source)
        (hS : ∀ y ∈ e.source, y ∈ a3b4_cycleSupport Y.hom
          (Function.locallyFinsuppWithin.single ((CartesianMonoidalCategory.snd X Y).left w) (1 : ℚ)) ↔ (e y).2 = 0),
        a3b4_IsHolChart Y.hom e →
        let W := flattenedSupportNeighborhood (Fin (nY - q) → ℂ) q e x hx
        let L := ambientChartCanonicalCapLinear Y q (nY - q) (by omega) e x hx
          ((hS x hx).mp hxS)
          (a3b4_cycleSupport Y.hom (Function.locallyFinsuppWithin.single ((CartesianMonoidalCategory.snd X Y).left w) (1 : ℚ)))
          hS W (flattenedSupportNeighborhood_subset_source (Fin (nY - q) → ℂ) q e x hx)
          W.isOpen (mem_flattenedSupportNeighborhood (Fin (nY - q) → ℂ) q e x hx)
        L (canonicalSupportedProductTraceDegree X nX hX hnX
          (TopCat.of (ComplexPoint Y)) T S hTS (2 * q) (2 * (nX + q))
          (by omega) (relativeCohomologyMap ℚ (2 * (nX + q))
            (productSupportComparisonPair X Y SΓ) δ)) = (a1p_degree (CartesianMonoidalCategory.snd X Y).left w : ℚ) • standardComplexLocalClass ℚ (nY - q) := by
  cases q with
  | zero =>
    letI : SmoothOfRelativeDimension nX X.hom := by rw [← hX]; infer_instance
    dsimp only
    intro δ hδ hTS x hx hxS e he hS hhol
    have hxcomp : x ∈ cycleComponentSupport Y ((CartesianMonoidalCategory.snd X Y).left w) := by
      rwa [← prime_cycle_analytic_support]
    exact canonical_prime_projection_zero_cap X Y nX hX hnX w hdeg δ hδ
      hTS x hxcomp nY (by omega) e he hS hhol
  | succ q =>
    letI : SmoothOfRelativeDimension nX X.hom := by rw [← hX]; infer_instance
    dsimp only
    intro δ hδ hTS x hx hxS e he hS hhol
    have hxcomp : x ∈ cycleComponentSupport Y ((CartesianMonoidalCategory.snd X Y).left w) := by
      rwa [← prime_cycle_analytic_support]
    exact canonical_prime_projection_positive_cap X Y nX q hX hnX w hdeg δ hδ
      hTS x hxcomp (nY - (q + 1)) (by omega) e he hS hhol

example := canonical_prime_projection_local_degree_aux_scale_mutation

end HodgeLean.Foundations.Motives
