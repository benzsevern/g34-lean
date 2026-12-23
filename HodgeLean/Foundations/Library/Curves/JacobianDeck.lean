module

public import HodgeLean.Foundations.Library.Curves.JacobianModel
public import HodgeLean.Foundations.Program.PrymSelectedRealizationProofsInterfaces
public import HodgeLean.Foundations.Program.G34Native.CurveFactorQuadraticCharacters

/-! # Inverse deck actions on a curve's projective Jacobian -/
@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint Manifold
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct CategoryTheory.MonObj ContDiff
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
/-- Inverse deck precomposition on the original integral-period characters.
Source: Birkenhake–Lange, Complex Abelian Varieties, §§1.2, 11.4. -/
def curvePeriodCharacters : Representation ℚ G (b3_periodLattice ℂ C →+ ℚ) where
  toFun g := b63g_precomp (b4_latticeAct ℂ g⁻¹)
  map_one' := by
    ext f x
    change f (b4_latticeAct ℂ (1 : G)⁻¹ x) = f x
    rw [inv_one, b4_latticeAct_one ha]
    rfl
  map_mul' g h := by
    ext f x
    change f (b4_latticeAct ℂ (g * h)⁻¹ x) =
      f (b4_latticeAct ℂ h⁻¹ (b4_latticeAct ℂ g⁻¹ x))
    rw [mul_inv_rev, b4_latticeAct_mul ha]
    rfl

set_option maxHeartbeats 200000 in
/-- The same inverse deck representation on the projective Jacobian's rational H¹.
Source: Birkenhake–Lange, §§1.2, 11.4; `curveJacobian_h1`. -/
def curveJacobianRepresentation : Representation ℚ G (HQ (curveJacobian C).X 1) :=
  (curveJacobian_h1 C).symm.conjRingEquiv.toMonoidHom.comp (curvePeriodCharacters C ha)

set_option maxHeartbeats 200000 in
/-- Holomorphic deck maps give algebraic endomorphisms with the prescribed inverse
pullback on rational H¹.
Source: Birkenhake–Lange, Theorem 4.5.1 and §11.4;
`g32x_exists_end_of_filtration`. -/
theorem curveJacobian_algebraic_deck (g : G) :
    ∃ f : AbelianEnd (curveJacobian C).X,
      homPullback f.hom 1 = curveJacobianRepresentation C ha g := by
  letI : IsCommMonObj (curveJacobian C).X := (curveJacobian C).commutative
  letI : IsIntegral (curveJacobian C).X.left := (curveJacobian C).integral
  letI : Smooth (curveJacobian C).X.hom := (curveJacobian C).smooth
  letI : IsProjective (curveJacobian C).X.hom := (curveJacobian C).projective
  let L := b3_periodLattice ℂ C
  let F := b3_periodF ℂ C
  let hF := b3_isWeightOne (E := ℂ) (C := C) (by simp)
  let hQ := curveIntersection_riemann C
  let φ := b4_latticeAct ℂ (C := C) g⁻¹
  have hφ := b63g_modelMap_filtration L F hF (curveIntersection C) hQ φ
    (b4_cplxAct_periodF ha g⁻¹)
  have hex := @g32x_exists_end_of_filtration (curveJacobian C).X
    (curveJacobian C).group (curveJacobian C).commutative
    (curveJacobian C).integral (curveJacobian C).smooth (curveJacobian C).projective
    (b63g_modelMap L F hF (curveIntersection C) hQ φ) hφ
  obtain ⟨f, hf⟩ := hex
  refine ⟨f, hf.trans ?_⟩
  apply LinearMap.ext
  intro v
  apply (curveJacobian_h1 C).injective
  change curveJacobian_h1 C (b63g_dualOperator _ _ v) =
    curveJacobian_h1 C ((curveJacobian_h1 C).symm _)
  rw [LinearEquiv.apply_symm_apply]
  apply AddMonoidHom.ext
  intro x
  exact markedCharacters_precomp (curveJacobian_mark C)
    (abelianPeriodEquiv (curveJacobian C).X) φ v x

#print axioms curvePeriodCharacters
#print axioms curveJacobianRepresentation
#print axioms curveJacobian_algebraic_deck
end HodgeLean.Foundations
