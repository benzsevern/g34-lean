module

public import HodgeLean.Foundations.Library.Curves.JacobianAbelMap
public import HodgeLean.Foundations.Program.SchoenSelectedGeometryAlgebraicInjection
public import HodgeLean.Foundations.Program.PrymSelectedRealizationMapsInterfaces

/-! # Marked Jacobian maps retaining their Abel comparisons -/
@[expose] public section

noncomputable section
set_option maxRecDepth 4000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped Manifold ContDiff CategoryTheory.MonObj
namespace HodgeLean.Foundations
open Program
attribute [local irreducible] b5_model b2_abelianF b5_periodEquiv
variable {C Y : Type}
variable [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ω C]
  [T2Space C] [CompactSpace C] [ConnectedSpace C]
variable [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ω Y]
  [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
local instance : Module.Finite ℤ (b3_periodLattice ℂ C) := b3_periodLattice_finite (by simp)
local instance : Module.Free ℤ (b3_periodLattice ℂ C) := b3_periodLattice_free
local instance : Module.Finite ℤ (b3_periodLattice ℂ Y) := b3_periodLattice_finite (by simp)
local instance : Module.Free ℤ (b3_periodLattice ℂ Y) := b3_periodLattice_free

set_option maxHeartbeats 400000 in
/-- A nonconstant map between the retained curve models induces an actual map
between their own Jacobians, retaining the original Abel maps and their point
comparisons. The same maps give bijective Abel pullbacks and the literal square.
Source: Birkenhake–Lange, §11.4; `b3_abelJacobi_natural`; Serre, GAGA, Proposition 13;
`curveJacobian_model_map` construction. -/
theorem curveJacobian_model_map_marked
    (M : ProjectiveCurveModel C) (N : ProjectiveCurveModel Y)
    (f : C → Y) (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f)
    (hnc : ∃ x y, f x ≠ f y) (q : M.X ⟶ N.X)
    (hq : ∀ x, Point.map q (M.comparison x) = N.comparison (f x)) (p : C) :
    letI := (curveJacobian C).group
    letI := (curveJacobian Y).group
    ∃ u : (curveJacobian C).X ⟶ (curveJacobian Y).X, IsMonHom u ∧
      ∃ jC : M.X ⟶ (curveJacobian C).X,
      ∃ jY : N.X ⟶ (curveJacobian Y).X,
      Function.Bijective (homPullback jC 1) ∧
      Function.Bijective (homPullback jY 1) ∧ jC ≫ u = q ≫ jY ∧
      Function.Injective (homPullback u 1) ∧
      (∃ ajC : C → b3_Jacobian ℂ C, b3_IsAbelJacobi ℂ C p ajC ∧
        ∀ x, Point.map jC (M.comparison x) =
          b5_thetaEquiv (b3_periodLattice ℂ C) (b3_periodF ℂ C)
            (b3_isWeightOne (Module.finrank_self ℂ)) (curveIntersection C)
            (curveIntersection_riemann C) (ajC x)) ∧
      (∃ ajY : Y → b3_Jacobian ℂ Y, b3_IsAbelJacobi ℂ Y (f p) ajY ∧
        ∀ y, Point.map jY (N.comparison y) =
          b5_thetaEquiv (b3_periodLattice ℂ Y) (b3_periodF ℂ Y)
            (b3_isWeightOne (Module.finrank_self ℂ)) (curveIntersection Y)
            (curveIntersection_riemann Y) (ajY y)) := by
  letI := (curveJacobian C).group
  letI := (curveJacobian Y).group
  letI : IsIntegral (curveJacobian C).X.left := (curveJacobian C).integral
  letI : Smooth (curveJacobian C).X.hom := (curveJacobian C).smooth
  letI : IsProjective (curveJacobian C).X.hom := (curveJacobian C).projective
  letI : IsIntegral (curveJacobian Y).X.left := (curveJacobian Y).integral
  letI : Smooth (curveJacobian Y).X.hom := (curveJacobian Y).smooth
  letI : IsProjective (curveJacobian Y).X.hom := (curveJacobian Y).projective
  letI := b2_latticeMap_discrete (b3_periodF ℂ C) (b3_isWeightOne (Module.finrank_self ℂ))
  letI := b2_latticeMap_discrete (b3_periodF ℂ Y) (b3_isWeightOne (Module.finrank_self ℂ))
  obtain ⟨g, hg, hgF⟩ := b3_exists_pushforward f hf
  obtain ⟨ajC, hajC, jC, hjC, hjCpoint⟩ := curveJacobian_abel_map C M p
  obtain ⟨ajY, hajY, jY, hjY, hjYpoint⟩ := curveJacobian_abel_map Y N (f p)
  let θC : b3_Jacobian ℂ C ≃ₜ ComplexPoint (curveJacobian C).X :=
    b5_thetaEquiv (b3_periodLattice ℂ C) (b3_periodF ℂ C)
      (b3_isWeightOne (Module.finrank_self ℂ)) (curveIntersection C) (curveIntersection_riemann C)
  let θY : b3_Jacobian ℂ Y ≃ₜ ComplexPoint (curveJacobian Y).X :=
    b5_thetaEquiv (b3_periodLattice ℂ Y) (b3_periodF ℂ Y)
      (b3_isWeightOne (Module.finrank_self ℂ)) (curveIntersection Y) (curveIntersection_riemann Y)
  have hθC := (b5_theta_holomorphicFunctions (b3_periodLattice ℂ C) (b3_periodF ℂ C)
    (b3_isWeightOne (Module.finrank_self ℂ)) (curveIntersection C) (curveIntersection_riemann C)).2.1
  have hθY := (b5_theta_holomorphicFunctions (b3_periodLattice ℂ Y) (b3_periodF ℂ Y)
    (b3_isWeightOne (Module.finrank_self ℂ)) (curveIntersection Y) (curveIntersection_riemann Y)).1
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim (curveJacobian C).X.left)
      (curveJacobian C).X.hom := inferInstance
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim (curveJacobian Y).X.left)
      (curveJacobian Y).X.hom := inferInstance
  have hθC' : ContMDiff 𝓘(ℂ, Fin (TopologicalSpace.dim (curveJacobian C).X.left) → ℂ)
      𝓘(ℂ, b5_V (b3_periodLattice ℂ C) (b3_periodF ℂ C)) ω θC.symm := hθC
  have hθY' : ContMDiff 𝓘(ℂ, b5_V (b3_periodLattice ℂ Y) (b3_periodF ℂ Y))
      𝓘(ℂ, Fin (TopologicalSpace.dim (curveJacobian Y).X.left) → ℂ) ω θY := hθY
  have hCpoint : ∀ x, Point.map jC (M.comparison x) = θC (ajC x) := hjCpoint
  have hYpoint : ∀ x, Point.map jY (N.comparison x) = θY (ajY x) := hjYpoint
  let F : ComplexPoint (curveJacobian C).X → ComplexPoint (curveJacobian Y).X :=
    fun x => θY (b2_torusHom (b3_periodF ℂ C) (b3_periodF ℂ Y) g hgF (θC.symm x))
  obtain ⟨u, hu⟩ := gagam_algebraize (curveJacobian C).X (curveJacobian Y).X F
    (hθY'.comp ((b2_torusHom_contMDiff _ _ g hgF).comp hθC'))
  have huPoint (x : b3_Jacobian ℂ C) :
      Point.map u (θC x) = θY (b2_torusHom (b3_periodF ℂ C) (b3_periodF ℂ Y) g hgF x) := by
    simpa only [F, θC.symm_apply_apply] using congrFun hu (θC x)
  have hmon : IsMonHom u := by
    apply g32x_isMonHom_of_pointMap_mul (curveJacobian Y).X (curveJacobian C).X u
    intro x y
    obtain ⟨s, rfl⟩ := θC.surjective x
    obtain ⟨t, rfl⟩ := θC.surjective y
    have hcadd : θC (s + t) = θC s * θC t := (b5_group (b3_periodLattice ℂ C) (b3_periodF ℂ C)
      (b3_isWeightOne (Module.finrank_self ℂ)) (curveIntersection C)
      (curveIntersection_riemann C)).2.1 s t
    have hyadd : ∀ s t, θY (s + t) = θY s * θY t := (b5_group (b3_periodLattice ℂ Y) (b3_periodF ℂ Y)
      (b3_isWeightOne (Module.finrank_self ℂ)) (curveIntersection Y)
      (curveIntersection_riemann Y)).2.1
    change Point.map u (θC s * θC t) = Point.map u (θC s) * Point.map u (θC t)
    calc
      Point.map u (θC s * θC t) = Point.map u (θC (s + t)) :=
        congrArg (Point.map u) hcadd.symm
      _ = θY (b2_torusHom _ _ g hgF (s + t)) := huPoint (s + t)
      _ = θY (b2_torusHom _ _ g hgF s + b2_torusHom _ _ g hgF t) :=
        congrArg θY ((b2_torusHom _ _ g hgF).map_add s t)
      _ = θY (b2_torusHom _ _ g hgF s) * θY (b2_torusHom _ _ g hgF t) := hyadd _ _
      _ = Point.map u (θC s) * Point.map u (θC t) :=
        congrArg₂ (fun x y => x * y) (huPoint s).symm (huPoint t).symm
  have hsquare : jC ≫ u = q ≫ jY := by
    apply g32x_over_hom_ext (curveJacobian Y).X
    funext z
    obtain ⟨x, rfl⟩ := M.comparison.surjective z
    change Point.map u (Point.map jC (M.comparison x)) =
      Point.map jY (Point.map q (M.comparison x))
    calc
      Point.map u (Point.map jC (M.comparison x)) = Point.map u (θC (ajC x)) :=
        congrArg (Point.map u) (hCpoint x)
      _ = θY (b2_torusHom _ _ g hgF (ajC x)) := huPoint (ajC x)
      _ = θY (ajY (f x)) := congrArg θY
        (b3_abelJacobi_natural (Module.finrank_self ℂ) (Module.finrank_self ℂ)
          f hf g hg hgF p ajC hajC ajY hajY x).symm
      _ = Point.map jY (N.comparison (f x)) := (hYpoint (f x)).symm
      _ = Point.map jY (Point.map q (M.comparison x)) :=
        congrArg (Point.map jY) (hq x).symm
  have hqi := s0_algebraic_curve_pullback_injective f hf hnc M.X N.X
    M.comparison N.comparison q hq
  refine ⟨u, hmon, jC, jY, hjC, hjY, hsquare, ?_, ⟨ajC, hajC, hCpoint⟩,
    ⟨ajY, hajY, hYpoint⟩⟩
  intro x y hxy
  apply hjY.injective
  apply hqi
  have hs := congrArg (fun v => homPullback v 1) hsquare
  simp only [spec_homPullback_comp] at hs
  have hx := LinearMap.congr_fun hs x
  have hy := LinearMap.congr_fun hs y
  exact hx.symm.trans ((congrArg (homPullback jC 1) hxy).trans hy)

#print axioms curveJacobian_model_map_marked
end HodgeLean.Foundations
