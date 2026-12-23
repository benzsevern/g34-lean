module

public import HodgeLean.Foundations.Library.Curves.JacobianDeck
public import HodgeLean.Foundations.Program.SchoenSelectedGeometryAbelJacobiNaturality
public import HodgeLean.Foundations.Program.SchoenSelectedGeometryOperatorComparison

/-! # Abel pullback and the original inverse deck action -/
@[expose] public section

noncomputable section
set_option maxRecDepth 2000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped Manifold ContDiff TensorProduct
namespace HodgeLean.Foundations
open Program Program.G34Native
attribute [local irreducible] b5_model b2_abelianF b5_periodEquiv
variable (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
  [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] [CompactSpace C] [ConnectedSpace C]
variable {G : Type} [Group G] [MulAction G C]
variable (ha : ∀ g : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : C => g • x))
local instance : Module.Finite ℤ (b3_periodLattice ℂ C) := b3_periodLattice_finite (by simp)
local instance : Module.Free ℤ (b3_periodLattice ℂ C) := b3_periodLattice_free

set_option maxHeartbeats 200000 in
/-- The marked inverse-deck representation is the period-model transpose.
Source: Birkenhake–Lange, §§1.2, 11.4; `markedCharacters_precomp`. -/
theorem curveJacobianRepresentation_model (g : G) (v : HQ (curveJacobian C).X 1) :
    curveJacobianRepresentation C ha g v =
      b63g_modelOperator (b3_periodLattice ℂ C) (b3_periodF ℂ C)
        (b3_isWeightOne (Module.finrank_self ℂ)) (curveIntersection C)
        (curveIntersection_riemann C) (b4_latticeAct ℂ g⁻¹) v := by
  apply (curveJacobian_h1 C).injective
  change curveJacobian_h1 C ((curveJacobian_h1 C).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  apply AddMonoidHom.ext
  intro x
  exact (markedCharacters_precomp (curveJacobian_mark C)
    (abelianPeriodEquiv (curveJacobian C).X) (b4_latticeAct ℂ g⁻¹) v x).symm

set_option maxHeartbeats 200000 in
/-- Abel pullback intertwines the marked Jacobian action with inverse deck pullback
on the original surface, at any Abel basepoint.
Source: Birkenhake–Lange, §11.4; `s0_abelJacobi_betti_naturality`. -/
theorem curveJacobian_abel_deck_betti (p : C) (aj : C → b3_Jacobian ℂ C)
    (haj : b3_IsAbelJacobi ℂ C p aj) (hc : Continuous aj)
    (g : G) (v : HQ (curveJacobian C).X 1) :
    let θ := b5_thetaEquiv (b3_periodLattice ℂ C) (b3_periodF ℂ C)
      (b3_isWeightOne (Module.finrank_self ℂ)) (curveIntersection C)
      (curveIntersection_riemann C)
    let A := AlgebraicTopology.Singular.cohomologyMap ℚ 1 (TopCat.ofHom ⟨aj, hc⟩)
    let T := AlgebraicTopology.Singular.cohomologyMap ℚ 1 (TopCat.ofHom ⟨θ, θ.continuous⟩)
    A (T (cupComparison (curveJacobian C).X 1 (curveJacobianRepresentation C ha g v))) =
      AlgebraicTopology.Singular.cohomologyMap ℚ 1
        (TopCat.ofHom ⟨fun x : C => g⁻¹ • x, (ha g⁻¹).continuous⟩)
        (A (T (cupComparison (curveJacobian C).X 1 v))) := by
  have hm := s0_model_operator_theta_comparison (b3_periodLattice ℂ C)
    (b3_periodF ℂ C) (b3_isWeightOne (Module.finrank_self ℂ))
    (curveIntersection C) (curveIntersection_riemann C)
    (b4_latticeAct ℂ (C := C) g⁻¹) (b4_cplxAct_periodF ha g⁻¹) v
  have hn := s0_abelJacobi_betti_naturality
    (fun x : C => g⁻¹ • x) (ha g⁻¹)
    (b4_latticeAct ℂ (C := C) g⁻¹) (b4_latticeAct_isPushforward ha g⁻¹)
    (b4_cplxAct_periodF ha g⁻¹) p p aj aj haj haj hc hc
  have hfinal := (congrArg (AlgebraicTopology.Singular.cohomologyMap ℚ 1
    (TopCat.ofHom ⟨aj, hc⟩)) hm).trans (LinearMap.congr_fun hn _)
  exact (congrArg (fun w => AlgebraicTopology.Singular.cohomologyMap ℚ 1
    (TopCat.ofHom ⟨aj, hc⟩) (AlgebraicTopology.Singular.cohomologyMap ℚ 1
      (TopCat.ofHom ⟨b5_thetaEquiv (b3_periodLattice ℂ C) (b3_periodF ℂ C)
        (b3_isWeightOne (Module.finrank_self ℂ)) (curveIntersection C)
        (curveIntersection_riemann C), (b5_thetaEquiv (b3_periodLattice ℂ C)
          (b3_periodF ℂ C) (b3_isWeightOne (Module.finrank_self ℂ))
          (curveIntersection C) (curveIntersection_riemann C)).continuous⟩)
      (cupComparison (curveJacobian C).X 1 w)))
    (curveJacobianRepresentation_model C ha g v)).trans hfinal

#print axioms curveJacobianRepresentation_model
#print axioms curveJacobian_abel_deck_betti
end HodgeLean.Foundations
