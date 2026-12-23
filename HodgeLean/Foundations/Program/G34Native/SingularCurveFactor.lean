module

public import HodgeLean.Foundations.Program.G34Native.CurveFactorData
public import HodgeLean.Foundations.Library.IntegralHomology.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Lift

@[expose] public section

/-! # The retained factor in the actual singular H¹ of its cover -/

noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct
namespace HodgeLean.Foundations.Program.G34Native

/-- Integral-linear rational functionals and additive rational characters, with their
pointwise rational scalar action.
Source: Bourbaki, Algebra, Ch. II, §2; additive maps are integral-linear. -/
def integralLinearCharacters (M : Type) [AddCommGroup M] [Module ℤ M] :
    (M →ₗ[ℤ] ℚ) ≃ₗ[ℚ] (M →+ ℚ) where
  toFun f := f.toAddMonoidHom
  invFun f :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun n x ↦ map_intCast_smul f ℤ ℤ n x }
  left_inv f := by ext; rfl
  right_inv f := by ext; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Rational singular H¹ identified with rational characters of actual integral singular H₁.
The coefficient comparison is the normalized singular coefficient extension.
Source: Hatcher, Algebraic Topology, §3.1, §3.A; `coefficient_baseChange`;
`cohomologyEquivDualHomology`. -/
def singularH1Characters (X : TopCat.{0}) :
    Cohomology ℚ X 1 ≃ₗ[ℚ] (Homology ℤ X 1 →+ ℚ) := by
  let c := (IntegralHomology.coefficient_chainMap X).choose
  have hc := (IntegralHomology.coefficient_chainMap X).choose_spec
  let e := (IntegralHomology.coefficient_baseChange X c hc).equiv
  exact (cohomologyEquivDualHomology ℚ X 1).trans (e.dualMap.trans
    ((LinearMap.liftBaseChangeEquiv ℚ).symm.trans (integralLinearCharacters _)))

variable {G : Type} [Group G] [Fintype G] {r : ℕ}
variable (D : GaloisCurveCover G r) (B : CurveFactorData D)
local instance singularCurvePeriodsFinite : Module.Finite ℤ (b3_periodLattice ℂ D.C) :=
  b3_periodLattice_finite (by simp)
local instance singularCurvePeriodsFree : Module.Free ℤ (b3_periodLattice ℂ D.C) :=
  b3_periodLattice_free

/-- The cover's singular H¹ marking on its original period lattice, using the normalized
integral singular-homology/period comparison.
Source: Farkas–Kra, Riemann Surfaces, Ch. III; Hatcher, §3.A; `b6m_period_comparison`. -/
def curveSingularPeriods : Cohomology ℚ (TopCat.of D.C) 1 ≃ₗ[ℚ]
    (b3_periodLattice ℂ D.C →+ ℚ) :=
  (singularH1Characters (TopCat.of D.C)).trans
    (markedCharacters (b6m_period_comparison D.C).choose.symm.toAddEquiv)

/-- The actual injection from factor H¹ into singular H¹ of its retained cover.
Source: Birkenhake–Lange, §§11.1, 12.1; Hatcher, §3.A. -/
def CurveFactorData.toSingularH1 :
    HQ (B.fiber D).X 1 →ₗ[ℚ] Cohomology ℚ (TopCat.of D.C) 1 :=
  (curveSingularPeriods D).symm.toLinearMap ∘ₗ
    saturatedCharacterExtension (b4_groupEnd ℂ B.coefficient) B.denominator B.projector_sq ∘ₗ
      (B.h1 D).toLinearMap

/-- The singular H¹ map is injective with the retained primitive projector normalization.
Source: Birkenhake–Lange, §12.1; `saturatedCharacters_retract`. -/
theorem CurveFactorData.toSingularH1_injective : Function.Injective (B.toSingularH1 D) :=
  (curveSingularPeriods D).symm.injective.comp
    ((Function.LeftInverse.injective
      (saturatedCharacters_retract _ _ B.projector_sq B.denominator_ne_zero)).comp
        (B.h1 D).injective)

/-- The image is exactly the primitive projector eigenspace inside actual singular H¹ of
the original cover, expressed through its specified period marking.
Source: Birkenhake–Lange, §12.1; `mem_saturatedCharacterRange_iff`. -/
theorem CurveFactorData.mem_singularH1_range_iff (u : Cohomology ℚ (TopCat.of D.C) 1) :
    u ∈ LinearMap.range (B.toSingularH1 D) ↔
      ∀ x : b3_periodLattice ℂ D.C,
        curveSingularPeriods D u (b4_groupEnd ℂ B.coefficient x) =
          B.denominator • curveSingularPeriods D u x := by
  rw [← mem_saturatedCharacterRange_iff _ _ B.projector_sq B.denominator_ne_zero]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨B.h1 D v, ?_⟩
    exact ((curveSingularPeriods D).apply_symm_apply _).symm
  · rintro ⟨v, hv⟩
    refine ⟨(B.h1 D).symm v, ?_⟩
    apply (curveSingularPeriods D).injective
    change curveSingularPeriods D ((curveSingularPeriods D).symm
      (saturatedCharacterExtension _ _ B.projector_sq (B.h1 D ((B.h1 D).symm v)))) = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact hv

end HodgeLean.Foundations.Program.G34Native
