module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.CurveFactorJacobianInclusion
public import HodgeLean.Foundations.Library.Abelian.ModelHomPullback

/-! # Pullback along the saturated Jacobian inclusion restricts characters (h46 unit HF-4.7b)

Any morphism from the saturated factor of a cover to that cover's Jacobian whose complex points map
by the point formula of `curveFactor_jacobian_closedImmersion` (`b5_thetaEquiv ∘ toJacobian`) pulls
a degree-one class back to the restriction of its period character to the saturated lattice. Library
form of HF-4.7b; the actual head inclusion `milneHeadInc s` is one such morphism
(`Prop46.milneHead_h1_pullback`). Implication from `b5_homPullback_period`. -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Papers
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

attribute [local irreducible] b5_model b2_abelianF b5_periodEquiv

local instance curveFactorJacobianPullbackPeriodsFinite {G : Type} [Group G] [Fintype G] {n : ℕ}
    (D : GaloisCurveCover G n) : Module.Finite ℤ (b3_periodLattice ℂ D.C) :=
  b3_periodLattice_finite (by simp)

local instance curveFactorJacobianPullbackPeriodsFree {G : Type} [Group G] [Fintype G] {n : ℕ}
    (D : GaloisCurveCover G n) : Module.Free ℤ (b3_periodLattice ℂ D.C) :=
  b3_periodLattice_free

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- HF-4.7b, library form: a morphism from the saturated factor to the Jacobian of the same cover
satisfying the point formula of `curveFactor_jacobian_closedImmersion` pulls back degree-one classes
to the restriction of their period characters to the saturated lattice. Source: Birkenhake–Lange,
Complex Abelian Varieties, 2nd ed. (2004), §1.2 (rational representation of a homomorphism) and
§§5.3, 12.1 (citation not checked against the text); `b5_homPullback_period`,
`curveFactor_jacobian_closedImmersion`. -/
theorem CurveFactorData.h1_homPullback_of_point {G : Type} [Group G] [Fintype G] {n : ℕ}
    (D : GaloisCurveCover G n) (B : CurveFactorData D) :
    let P := B.fiber D
    let A : AbelianQuotient.Variety := ⟨P.X, P.grp, P.comm, P.integral, P.smooth, P.projective⟩
    ∀ i : AbelianQuotient.Hom A (curveJacobian D.C),
      (∀ x : ComplexPoint P.X,
        Point.map i.hom x =
          b5_thetaEquiv (b3_periodLattice ℂ D.C) (b3_periodF ℂ D.C)
            (b3_isWeightOne (Module.finrank_self ℂ)) (curveIntersection D.C)
            (curveIntersection_riemann D.C) (B.toJacobian D x)) →
      ∀ χ : HQ (curveJacobian D.C).X 1,
        B.h1 D (homPullback i.hom 1 χ) =
          (curveJacobian_h1 D.C χ).comp (B.lattice D).subtype.toAddMonoidHom := by
  intro P A i hi χ
  let a := b4_groupEnd ℂ (C := D.C) B.coefficient
  let N := B.denominator
  let Λ := b3_periodLattice ℂ D.C
  let F := b3_periodF ℂ D.C
  let hF : b2_IsWeightOne Λ F := b3_isWeightOne (Module.finrank_self ℂ)
  let haF := b4_groupEnd_periodF D.holomorphic_action B.coefficient
  let L := projectorLattice a N
  let FL := projectorF a N F
  letI : Module.Finite ℤ L := Module.Finite.of_injective L.subtype Subtype.val_injective
  letI : Module.Free ℤ L :=
    Module.Free.of_basis (Submodule.basisOfPid (Module.Free.chooseBasis ℤ Λ) L).2
  let hFL := projectorWeightOne a N B.projector_sq B.denominator_ne_zero F hF haF
  let QL := projectorQ a N B.intersection
  let hQL := projectorRiemann a N F B.intersection
    (b3_intersectionForm_isRiemannForm (Module.finrank_self ℂ) B.intersection B.intersection_spec)
  let θP : b2_torus L FL ≃ₜ ComplexPoint A.X := b5_thetaEquiv L FL hFL QL hQL
  have hu : ∀ t, Point.map i.hom (θP t) =
      b5_thetaEquiv Λ F hF (curveIntersection D.C) (curveIntersection_riemann D.C)
        (b2_torusHom FL F L.subtype.toAddMonoidHom le_rfl t) := by
    intro t
    refine (hi (θP t)).trans ?_
    exact congrArg (fun z => b5_thetaEquiv Λ F hF (curveIntersection D.C)
      (curveIntersection_riemann D.C) (saturatedTorusInclusion a N F z)) (θP.symm_apply_apply t)
  have key := Library.Abelian.ModelHomPullback.b5_homPullback_period L Λ FL hFL QL hQL F hF
    (curveIntersection D.C) (curveIntersection_riemann D.C) L.subtype.toAddMonoidHom le_rfl
    i.hom hu χ
  apply AddMonoidHom.ext
  intro y
  have h1 : B.h1 D (homPullback i.hom 1 χ) y =
      abelianPeriodEquiv A.X (homPullback i.hom 1 χ) (b5_periodEquiv L FL hFL QL hQL y) := rfl
  have h2 : ((curveJacobian_h1 D.C χ).comp (B.lattice D).subtype.toAddMonoidHom) y =
      abelianPeriodEquiv (curveJacobian D.C).X χ
        (b5_periodEquiv Λ F hF (curveIntersection D.C) (curveIntersection_riemann D.C)
          (L.subtype.toAddMonoidHom y)) := rfl
  rw [h1, h2]
  exact key y

#print axioms CurveFactorData.h1_homPullback_of_point

end HodgeLean.Foundations.Program.G34Native
