module

public import HodgeLean.Foundations.Library.Curves.ProjectiveModel
public import HodgeLean.Foundations.Library.Curves.JacobianModel
public import HodgeLean.Foundations.Program.SchoenSelectedGeometryAbelJacobiBijective
public import HodgeLean.Foundations.Program.SchoenSelectedGeometryBettiSquare

/-! # Algebraic Abel maps to the original curve's Jacobian -/
@[expose] public section

noncomputable section
set_option maxRecDepth 2000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint Manifold
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct ContDiff
namespace HodgeLean.Foundations
open Program Program.G34Native
variable (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
  [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] [CompactSpace C] [ConnectedSpace C]
local instance : Module.Finite ℤ (b3_periodLattice ℂ C) := b3_periodLattice_finite (by simp)
local instance : Module.Free ℤ (b3_periodLattice ℂ C) := b3_periodLattice_free

set_option maxHeartbeats 400000 in
/-- The Abel map from a retained projective model to the original surface's own
period Jacobian is algebraic and induces an equivalence on rational H¹.
Source: Birkenhake–Lange, Complex Abelian Varieties, §11.4; Forster, §21;
Serre, GAGA, Proposition 13. -/
theorem curveJacobian_abel_map (M : ProjectiveCurveModel C) (p : C) :
    ∃ aj : C → b3_Jacobian ℂ C, b3_IsAbelJacobi ℂ C p aj ∧
      ∃ j : M.X ⟶ (curveJacobian C).X,
        Function.Bijective (homPullback j 1) ∧ ∀ x,
          Point.map j (M.comparison x) =
            b5_theta (b3_periodLattice ℂ C) (b3_periodF ℂ C)
              (b3_isWeightOne (Module.finrank_self ℂ)) (curveIntersection C)
              (curveIntersection_riemann C) (aj x) := by
  let L := b3_periodLattice ℂ C
  let F := b3_periodF ℂ C
  have hF : b2_IsWeightOne L F := b3_isWeightOne (by simp)
  let Q := curveIntersection C
  have hQ := curveIntersection_riemann C
  letI := b2_latticeMap_discrete F hF
  letI : IsIntegral (curveJacobian C).X.left := (curveJacobian C).integral
  letI : Smooth (curveJacobian C).X.hom := (curveJacobian C).smooth
  letI : IsProjective (curveJacobian C).X.hom := (curveJacobian C).projective
  obtain ⟨aj, haj⟩ := b3_exists_abelJacobi (E := ℂ) (by simp) p
  have ha := b3_abelJacobi_holomorphic (E := ℂ) (by simp) p aj haj
  letI : SmoothOfRelativeDimension
      (TopologicalSpace.dim (curveJacobian C).X.left) (curveJacobian C).X.hom :=
    inferInstance
  let theta : b3_Jacobian ℂ C → ComplexPoint (curveJacobian C).X :=
    b5_theta L F hF Q hQ
  have hθ : ContMDiff 𝓘(ℂ, b5_V L F)
      𝓘(ℂ, Fin (TopologicalSpace.dim (curveJacobian C).X.left) → ℂ) ω theta :=
    (b5_theta_holomorphicFunctions L F hF Q hQ).1
  obtain ⟨j, hj⟩ := gagam_algebraize M.X (curveJacobian C).X
    (fun z => theta (aj (M.comparison.symm z))) (hθ.comp (ha.comp M.inverse_holomorphic))
  have hjpoint (x : C) : Point.map j (M.comparison x) =
      b5_theta L F hF Q hQ (aj x) := by
    simpa only [theta, M.comparison.symm_apply_apply] using congrFun hj (M.comparison x)
  let θ : b3_Jacobian ℂ C ≃ₜ ComplexPoint (curveJacobian C).X :=
    b5_thetaEquiv L F hF Q hQ
  have hb := s0_abelJacobi_rational_pullback_bijective (by simp) p aj haj ha.continuous
  have hs : Function.Bijective (AlgebraicTopology.Singular.cohomologyMap ℚ 1
      (TopCat.ofHom (Point.continuousMap j))) := by
    apply s0_pullback_bijective_of_homeomorph_square M.comparison θ
      (TopCat.ofHom ⟨aj, ha.continuous⟩) (TopCat.ofHom (Point.continuousMap j)) 1 _ hb
    ext x : 1
    exact hjpoint x
  refine ⟨aj, haj, j, ?_, hjpoint⟩
  exact (cupComparison M.X 1).symm.bijective.comp
    (hs.comp (cupComparison (curveJacobian C).X 1).bijective)

#print axioms curveJacobian_abel_map
end HodgeLean.Foundations
