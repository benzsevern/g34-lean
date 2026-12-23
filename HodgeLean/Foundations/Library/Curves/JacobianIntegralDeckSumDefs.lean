module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Curves.JacobianDeck

/-! # Integral sums of algebraic deck maps on the curve Jacobian -/

@[expose] public section

noncomputable section
open HodgeLean.Adapters HodgeLean.RealDefs
open scoped CategoryTheory.MonObj Manifold ContDiff

namespace HodgeLean.Foundations
open Program

/-- Evaluate signed integral coefficients using algebraic deck maps indexed by
their inverse pullbacks.
Source: G34 v1.5, Proposition 4.6, step 2; `b4_groupEnd` and
`g32y_abelianEnd_sum_hom`. -/
def curveJacobianIntegralDeckSum
    {G : Type*} [Group G] [Fintype G]
    (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] [CompactSpace C]
    [ConnectedSpace C] (a : G → ℤ)
    (f : G → AbelianEnd (curveJacobian C).X) :
    AbelianEnd (curveJacobian C).X :=
  ∑ g, a g • f g⁻¹

example
    {G : Type*} [Group G] [Fintype G]
    (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] [CompactSpace C]
    [ConnectedSpace C] (a : G → ℤ)
    (f : G → AbelianEnd (curveJacobian C).X) :
    curveJacobianIntegralDeckSum C a f = ∑ g, a g • f g⁻¹ := rfl

end HodgeLean.Foundations
