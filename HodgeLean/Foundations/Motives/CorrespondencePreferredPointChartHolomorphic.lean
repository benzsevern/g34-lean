module

public import HodgeLean.Foundations.Motives.CorrespondencePreferredPointNormalChart
public import HodgeLean.Foundations.Library.Analytic.Analytification

@[expose] public section

/-! # Holomorphic normalization of the preferred actual point charts
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular AlgebraicGeometry.SingularCycles HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Analytic
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original preferred algebraic chart, with its zero-dimensional tangent
factor, satisfies the existing holomorphic normal-chart predicate.
Source: `f4_isHolFun_iff_contMDiffOn`; complex-point manifold charts. -/
theorem preferredPointNormalChart_isHolChart (X : Over (Spec ↧ℂ)) (n : ℕ)
    [SmoothOfRelativeDimension n X.hom] [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom]
    (x : ComplexPoint X) : a3b4_IsHolChart X.hom (preferredPointNormalChart X n x) := by
  constructor
  · intro j
    exact Fin.elim0 j
  · intro j
    apply (f4_isHolFun_iff_contMDiffOn X n
      (fun y => (preferredPointNormalChart X n x y).2 j)
      (preferredPointNormalChart X n x).open_source).mpr
    have hc : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
        (localChart X n x) (localChart X n x).source := contMDiffOn_chart
    exact (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).contMDiff.comp_contMDiffOn hc

#print axioms preferredPointNormalChart_isHolChart

/-- The preferred point normal chart carries exactly the original complex
local class, with no additional scalar.
Source: `complexLocalOrientation_eq_localClassOfChart`; Hatcher, §3.3. -/
theorem preferredPointNormalChart_localClass (X : Over (Spec ↧ℂ)) (n : ℕ)
    [SmoothOfRelativeDimension n X.hom] (x : ComplexPoint X)
    (hx : x ∈ (pointChart (preferredPointNormalChart X n x)).source) :
    localClassOfChart n (pointChart (preferredPointNormalChart X n x)) x hx =
      complexLocalOrientation X n x := by
  simpa only [pointChart_preferredPointNormalChart] using
    (complexLocalOrientation_eq_localClassOfChart X n x).symm

#print axioms preferredPointNormalChart_localClass
end HodgeLean.Foundations.Motives
