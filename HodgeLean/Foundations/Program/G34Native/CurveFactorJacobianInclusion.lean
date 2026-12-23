module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.CurveFactorJacobianInclusionProofs

/-! # Algebraic inclusion in the Jacobian of the retained cover

An implication from the retained curve and its saturated factor data supplies
the algebraic inclusion of that factor in the same curve's Jacobian.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Papers
open scoped CategoryTheory.MonObj Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native

local instance curveFactorJacobianSpecPeriodsFinite {G : Type} [Group G] [Fintype G] {n : ℕ}
    (D : GaloisCurveCover G n) : Module.Finite ℤ (b3_periodLattice ℂ D.C) :=
  b3_periodLattice_finite (by simp)

local instance curveFactorJacobianSpecPeriodsFree {G : Type} [Group G] [Fintype G] {n : ℕ}
    (D : GaloisCurveCover G n) : Module.Free ℤ (b3_periodLattice ℂ D.C) :=
  b3_periodLattice_free

set_option maxHeartbeats 400000 in
/-- The saturated period inclusion is a closed immersion of the actual abelian varieties.
Source: Birkenhake–Lange, Complex Abelian Varieties, §§2.2, 5.3 and 12.1;
Serre, Géométrie algébrique et géométrie analytique (1956), §4, no. 19, Proposition 15; `CurveFactorData.toJacobian_injective`. -/
theorem curveFactor_jacobian_closedImmersion {G : Type} [Group G] [Fintype G] {n : ℕ}
    (D : GaloisCurveCover G n) (B : CurveFactorData D) :
    let P := B.fiber D
    let A : AbelianQuotient.Variety := ⟨P.X, P.grp, P.comm, P.integral, P.smooth, P.projective⟩
    ∃ i : AbelianQuotient.Hom A (curveJacobian D.C),
      IsClosedImmersion i.hom.left ∧
      ∀ x : ComplexPoint P.X,
        Point.map i.hom x =
          b5_thetaEquiv (b3_periodLattice ℂ D.C) (b3_periodF ℂ D.C)
            (b3_isWeightOne (Module.finrank_self ℂ)) (curveIntersection D.C)
            (curveIntersection_riemann D.C) (B.toJacobian D x) :=
  curveFactor_jacobian_closedImmersion_aux D B

set_option maxHeartbeats 400000 in
example {G : Type} [Group G] [Fintype G] {n : ℕ}
    (D : GaloisCurveCover G n) (B : CurveFactorData D) :
    let P := B.fiber D
    let A : AbelianQuotient.Variety := ⟨P.X, P.grp, P.comm, P.integral, P.smooth, P.projective⟩
    ∃ i : AbelianQuotient.Hom A (curveJacobian D.C),
      IsClosedImmersion i.hom.left ∧
      ∀ x : ComplexPoint P.X,
        Point.map i.hom x =
          b5_thetaEquiv (b3_periodLattice ℂ D.C) (b3_periodF ℂ D.C)
            (b3_isWeightOne (Module.finrank_self ℂ)) (curveIntersection D.C)
            (curveIntersection_riemann D.C) (B.toJacobian D x) :=
  curveFactor_jacobian_closedImmersion D B

end HodgeLean.Foundations.Program.G34Native
