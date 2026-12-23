module

public import HodgeLean.Foundations.Program.G34Native.SingularCurveFactor
public import HodgeLean.Foundations.Program.G34Native.CurveFactorQuadraticCharacters
public import HodgeLean.Foundations.Program.G34Native.SaturatedCharacterOperators

@[expose] public section

/-! # Quadratic compatibility in the retained singular H¹ image -/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program.G34Native
variable {G : Type} [Group G] [Fintype G] {r : ℕ}
variable (D : GaloisCurveCover G r) (B : CurveFactorData D)
local instance : Module.Finite ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_finite (by simp)
local instance : Module.Free ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_free

/-- The dual ambient operator, read in the original singular-period marking. This definition
keeps the group-ring coefficient of the retained cover; it uses no deck-equivariance claim
about an independently chosen comparison.
Source: Birkenhake–Lange, Complex Abelian Varieties, §§1.1–1.2, 12.1; Hatcher, §3.A. -/
def CurveFactorData.singularQuadratic : Module.End ℚ (Cohomology ℚ (TopCat.of D.C) 1) :=
  (curveSingularPeriods D).symm.toLinearMap ∘ₗ
    b63g_precomp (b4_groupEnd ℂ B.quadratic_coefficient) ∘ₗ
      (curveSingularPeriods D).toLinearMap

/-- The factor's injection intertwines its cohomological J with the specified ambient dual
operator. Both sides retain the normalized projector inclusion and its denominator.
Source: Birkenhake–Lange, §§1.2, 12.1; `saturatedCharacterExtension_precomp`. -/
theorem CurveFactorData.toSingularH1_quadratic (u : HQ (B.fiber D).X 1) :
    B.toSingularH1 D ((B.fiber D).W.J u) =
      B.singularQuadratic D (B.toSingularH1 D u) := by
  apply (curveSingularPeriods D).injective
  simp only [CurveFactorData.toSingularH1, CurveFactorData.singularQuadratic,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  have he : B.h1 D ((B.fiber D).W.J u) = (B.h1 D u).comp (B.operator D) := by
    ext x
    exact B.h1_quadratic D u x
  rw [he]
  exact saturatedCharacterExtension_precomp _ _ _ B.projector_sq B.commutes (B.h1 D u)

/-- On the actual factor image, the ambient dual operator has square -3.
Source: G34 v1.5, Lemma 3.3; the factor's quadratic equation and its intertwining map. -/
theorem CurveFactorData.singularQuadratic_sq_on_image (u : HQ (B.fiber D).X 1) :
    B.singularQuadratic D (B.singularQuadratic D (B.toSingularH1 D u)) =
      (-3 : ℚ) • B.toSingularH1 D u := by
  rw [← B.toSingularH1_quadratic D, ← B.toSingularH1_quadratic D]
  have hs := LinearMap.congr_fun (B.fiber D).W.J_sq u
  change (B.fiber D).W.J ((B.fiber D).W.J u) = (-3 : ℚ) • u at hs
  rw [hs, map_smul]

#print axioms CurveFactorData.singularQuadratic
#print axioms CurveFactorData.toSingularH1_quadratic
#print axioms CurveFactorData.singularQuadratic_sq_on_image
end HodgeLean.Foundations.Program.G34Native
