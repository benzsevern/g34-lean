module

public import HodgeLean.Foundations.Program.TorusAlgebraization
public import HodgeLean.Foundations.Program.SchoenSelectedGeometryThetaExponential
public import HodgeLean.Foundations.AbelianQuotient.Surjectivity
public import HodgeLean.Adapters.LatticeClassHQDefs

/-! # Degree-one pullback along a homomorphism of B5 models

A morphism `u` between two B5 models whose complex points are given, through the theta
homeomorphisms, by the torus map `b2_torusHom φ` of a filtration-compatible lattice map
`φ : L →+ Λ` pulls rational degree-one classes back by precomposition with `φ` on the marked
periods `b5_periodEquiv`. This is the non-endomorphism form of the rational representation
(Birkenhake–Lange §1.2): for endomorphisms built from a lattice map the same statement is
`g32x_exists_end_of_filtration`.

Route: the analytic representation of `u` is `D_Λ ∘ φ_ℂ ∘ D_L⁻¹`, with `D` the period derivative
(`s0_theta_cover_exponential`), and `abelianPeriod_homPullback_analyticRepresentation` turns it
into the period formula. -/

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct CategoryTheory.MonObj
namespace HodgeLean.Foundations.Library.Abelian.ModelHomPullback

open HodgeLean.Foundations.Program HodgeLean.Foundations.AbelianQuotient

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- A morphism of B5 models acting on points by the torus map of a lattice map `φ` pulls back
degree-one classes by precomposition with `φ` on the marked periods.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), §1.2 (rational and analytic
representations of a homomorphism) and Theorem 4.5.1 (citation not checked against the text);
`abelianPeriod_homPullback_analyticRepresentation`, `s0_theta_cover_exponential`. -/
theorem b5_homPullback_period
    (L Λ : Type) [AddCommGroup L] [Module.Finite ℤ L] [Module.Free ℤ L]
    [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (FL : Submodule ℂ (ℂ ⊗[ℤ] L)) (hFL : b2_IsWeightOne L FL)
    (QL : LinearMap.BilinForm ℤ L) (hQL : b2_IsRiemannForm L FL QL)
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q)
    (φ : L →+ Λ) (hφ : FL ≤ F.comap (b2_cplxMap φ)) :
    letI := b5_groupObj L FL hFL QL hQL
    letI : IsIntegral (b5_model L FL hFL QL).left := b5_integral L FL hFL QL hQL
    letI := b5_smooth L FL hFL QL hQL
    letI := b5_projective L FL hFL QL hQL
    letI := b5_groupObj Λ F hF Q hQ
    letI : IsIntegral (b5_model Λ F hF Q).left := b5_integral Λ F hF Q hQ
    letI := b5_smooth Λ F hF Q hQ
    letI := b5_projective Λ F hF Q hQ
    ∀ u : b5_model L FL hFL QL ⟶ b5_model Λ F hF Q,
      (∀ t, Point.map u (b5_thetaEquiv L FL hFL QL hQL t) =
        b5_thetaEquiv Λ F hF Q hQ (b2_torusHom FL F φ hφ t)) →
      ∀ (x : HQ (b5_model Λ F hF Q) 1) (l : L),
        abelianPeriodEquiv _ (homPullback u 1 x) (b5_periodEquiv L FL hFL QL hQL l) =
          abelianPeriodEquiv _ x (b5_periodEquiv Λ F hF Q hQ (φ l)) := by
  letI := b5_groupObj L FL hFL QL hQL
  letI : IsIntegral (b5_model L FL hFL QL).left := b5_integral L FL hFL QL hQL
  letI := b5_smooth L FL hFL QL hQL
  letI := b5_projective L FL hFL QL hQL
  letI := b5_groupObj Λ F hF Q hQ
  letI : IsIntegral (b5_model Λ F hF Q).left := b5_integral Λ F hF Q hQ
  letI := b5_smooth Λ F hF Q hQ
  letI := b5_projective Λ F hF Q hQ
  intro u hu x l
  let DL := b5_periodLinearEquiv L FL hFL QL hQL
  let DΛ := b5_periodLinearEquiv Λ F hF Q hQ
  let cL := b2_coord ((ℂ ⊗[ℤ] L) ⧸ FL)
  let cΛ := b2_coord ((ℂ ⊗[ℤ] Λ) ⧸ F)
  let M : ((ℂ ⊗[ℤ] L) ⧸ FL) →ₗ[ℂ] ((ℂ ⊗[ℤ] Λ) ⧸ F) := FL.mapQ F (b2_cplxMap φ) hφ
  let A := DΛ.toLinearMap ∘ₗ cΛ.toLinearMap ∘ₗ M ∘ₗ cL.symm.toLinearMap ∘ₗ DL.symm.toLinearMap
  have hexpL := s0_theta_cover_exponential L FL hFL QL hQL
  have hexpΛ := s0_theta_cover_exponential Λ F hF Q hQ
  have hA : ∀ w, Additive.toMul (complexExponential (b5_model Λ F hF Q)
      (TopologicalSpace.dim (b5_model Λ F hF Q).left) (A w)) =
      Point.map u (Additive.toMul (complexExponential (b5_model L FL hFL QL)
        (TopologicalSpace.dim (b5_model L FL hFL QL).left) w)) := by
    intro w
    let v := cL.symm (DL.symm w)
    have hw : w = b5_periodDerivative L FL hFL QL hQL (cL v) := by
      change w = DL (cL (cL.symm (DL.symm w)))
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    have hAw : A w = b5_periodDerivative Λ F hF Q hQ (cΛ (M v)) := rfl
    have hθL : Additive.toMul (complexExponential (b5_model L FL hFL QL)
        (TopologicalSpace.dim (b5_model L FL hFL QL).left) w) =
        b5_thetaEquiv L FL hFL QL hQL (QuotientAddGroup.mk v) := by
      rw [hw, ← hexpL]
      exact (b5_theta_descent L FL hFL QL hQL v).symm
    have hθΛ : b5_thetaEquiv Λ F hF Q hQ (b2_torusHom FL F φ hφ (QuotientAddGroup.mk v)) =
        Additive.toMul (complexExponential (b5_model Λ F hF Q)
          (TopologicalSpace.dim (b5_model Λ F hF Q).left) (A w)) := by
      rw [hAw, ← hexpΛ]
      exact b5_theta_descent Λ F hF Q hQ (M v)
    rw [hθL, hu, hθΛ]
  have hp := AbelianQuotient.abelianPeriod_homPullback_analyticRepresentation u A hA x
    (b5_periodEquiv L FL hFL QL hQL l)
  have hl : (⟨A (b5_periodEquiv L FL hFL QL hQL l : _),
      AbelianQuotient.homPullback_analyticRepresentation_mem_lattice u A hA _⟩ :
        abelianPeriodLattice (b5_model Λ F hF Q)) = b5_periodEquiv Λ F hF Q hQ (φ l) := by
    apply Subtype.ext
    change DΛ (cΛ (M (cL.symm (DL.symm (DL (b5_lattice L FL l)))))) =
      b5_periodDerivative Λ F hF Q hQ (b5_lattice Λ F (φ l))
    rw [LinearEquiv.symm_apply_apply]
    change DΛ (cΛ (M (cL.symm (cL (b2_latticeMap L FL l))))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have he : ∀ y m, abelianPeriodEquiv (b5_model L FL hFL QL) y m =
      abelianPeriod (b5_model L FL hFL QL) y m :=
    Classical.choose_spec (spec_abelianPeriod_equiv (b5_model L FL hFL QL))
  have he' : ∀ y m, abelianPeriodEquiv (b5_model Λ F hF Q) y m =
      abelianPeriod (b5_model Λ F hF Q) y m :=
    Classical.choose_spec (spec_abelianPeriod_equiv (b5_model Λ F hF Q))
  exact (he _ _).trans (hp.trans ((congrArg _ hl).trans (he' _ _).symm))

#print axioms b5_homPullback_period

end HodgeLean.Foundations.Library.Abelian.ModelHomPullback
