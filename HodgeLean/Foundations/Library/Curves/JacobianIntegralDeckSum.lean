module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Curves.JacobianIntegralDeckSumProofs

/-!
An implication from an algebraic inverse-deck assignment gives the marked
degree-one action of a specified integral deck sum.
-/

@[expose] public section

noncomputable section
open HodgeLean.Adapters HodgeLean.RealDefs
open scoped CategoryTheory.MonObj Manifold ContDiff

namespace HodgeLean.Foundations
open Program

set_option maxHeartbeats 400000 in
/-- The signed algebraic sum pulls back by the transpose of the original
integral period operator in the curve's own Jacobian marking.
Source: G34 v1.5, Proposition 4.6, step 2; `curveJacobianRepresentation`
and `g32y_homPullback_prod`. -/
theorem curveJacobian_integralDeckSum_period
    {G : Type} [Group G] [Fintype G]
    (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] [CompactSpace C]
    [ConnectedSpace C] [MulAction G C]
    (ha : ∀ g : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : C => g • x))
    (a : G → ℤ)
    (f : G → AbelianEnd (curveJacobian C).X)
    (hf : ∀ g, homPullback (f g).hom 1 = curveJacobianRepresentation C ha g)
    (x : HQ (curveJacobian C).X 1)
    (l : b2_abelianLattice (curveJacobian C).X) :
    let e := curveJacobian_mark C
    abelianPeriod (curveJacobian C).X
        (abelianEndAction (curveJacobian C).X (curveJacobianIntegralDeckSum C a f) x) l =
      abelianPeriod (curveJacobian C).X x (e (b4_groupEnd ℂ a (e.symm l))) :=
  curveJacobian_integralDeckSum_period_aux C ha a f hf x l

set_option maxHeartbeats 400000 in
example
    {G : Type} [Group G] [Fintype G]
    (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] [CompactSpace C]
    [ConnectedSpace C] [MulAction G C]
    (ha : ∀ g : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : C => g • x))
    (a : G → ℤ)
    (f : G → AbelianEnd (curveJacobian C).X)
    (hf : ∀ g, homPullback (f g).hom 1 = curveJacobianRepresentation C ha g)
    (x : HQ (curveJacobian C).X 1)
    (l : b2_abelianLattice (curveJacobian C).X) :
    let e := curveJacobian_mark C
    abelianPeriod (curveJacobian C).X
        (abelianEndAction (curveJacobian C).X (curveJacobianIntegralDeckSum C a f) x) l =
      abelianPeriod (curveJacobian C).X x (e (b4_groupEnd ℂ a (e.symm l))) :=
  curveJacobian_integralDeckSum_period C ha a f hf x l

end HodgeLean.Foundations
