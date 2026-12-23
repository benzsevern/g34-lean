module

public import HodgeLean.Foundations.Motives.CorrespondenceAbsolutePointCoclass
public import HodgeLean.Adapters.LefschetzOneOneAlgebraicAbelian11ComparisonProofs

@[expose] public section

/-! # The original sheaf point class and its actual absolute coclass
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original absolute point coclass compares to the original component
sheaf class at every point on a connected smooth projective variety.
Source: Borel--Haefliger (1961), §2; Hatcher, Algebraic Topology, §3.1. -/
theorem absolutePointCoclass_field_comparison (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] [PreconnectedSpace (ComplexPoint X)]
    (x : X.left) (hx : Order.coheight x = d) (y : ComplexPoint X) :
    singularToFieldCohomology ℚ X (2 * d) (absolutePointCoclass X d y) =
      cycleComponentSheafClass X x hx := by
  obtain ⟨y₀, hy₀⟩ := exists_supportedSingularClass_supportEnlarge_eq X d x hx
  have h := bh11_forget_support_singular_aux X ⊤ (2 * d)
    (supportEnlarge X (le_top : cycleComponentAnalyticClosedSupport X x ≤ ⊤) (2 * d)
      (cycleComponentSupportedInjectiveClass X x hx))
  rw [hy₀] at h
  have hc : singularToFieldCohomology ℚ X (2 * d) (absolutePointCoclass X d y₀) =
      cycleComponentSheafClass X x hx := by
    change _ = ComplexPoint.forgetSupport ℚ X _ (2 * d) _
    rw [forgetSupport_restrict X (le_top : cycleComponentAnalyticClosedSupport X x ≤ ⊤)]
    exact h
  have he : absolutePointCoclass X d y = absolutePointCoclass X d y₀ := by
    unfold absolutePointCoclass
    rw [pointCoclassPullback_eq X d y y₀]
  exact (congrArg (singularToFieldCohomology ℚ X (2 * d)) he).trans hc

#print axioms absolutePointCoclass_field_comparison
end HodgeLean.Foundations.Motives
