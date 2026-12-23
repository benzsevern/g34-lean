module

public import HodgeLean.Foundations.Program.G34Native.CurveFactorSingularOperators
public import HodgeLean.Foundations.Program.G34Native.QuadraticIntertwiner

@[expose] public section

/-! # The factor as a quadratic space in its actual singular H¹ image -/
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.WeilHermitian
namespace HodgeLean.Foundations.Program.G34Native
variable {G : Type} [Group G] [Fintype G] {r : ℕ}
variable (D : GaloisCurveCover G r) (B : CurveFactorData D)
local instance : Module.Finite ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_finite (by simp)
local instance : Module.Free ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_free

/-- The ambient dual quadratic operator restricted to the actual singular image.
Source: Birkenhake–Lange, Complex Abelian Varieties, §§1.2, 12.1;
`CurveFactorData.toSingularH1_quadratic`. -/
def CurveFactorData.singularImageQuadratic :
    Module.End ℚ (LinearMap.range (B.toSingularH1 D)) :=
  LinearMap.codRestrict _
    (B.singularQuadratic D ∘ₗ (LinearMap.range (B.toSingularH1 D)).subtype) (by
      rintro ⟨_, u, rfl⟩
      exact ⟨(B.fiber D).W.J u, B.toSingularH1_quadratic D u⟩)

/-- The restricted quadratic equation is the equation of the geometric factor's J.
Source: G34 v1.5, Lemma 3.3; `CurveFactorData.singularQuadratic_sq_on_image`. -/
theorem CurveFactorData.singularImageQuadratic_sq :
    B.singularImageQuadratic D ∘ₗ B.singularImageQuadratic D = (-3 : ℚ) • LinearMap.id := by
  apply LinearMap.ext
  rintro ⟨x, u, rfl⟩
  apply Subtype.ext
  exact B.singularQuadratic_sq_on_image D u

/-- The original singular injection, now as a rational equivalence onto its actual range.
Source: Birkenhake–Lange, §§1.2, 12.1; `CurveFactorData.toSingularH1_injective`. -/
def CurveFactorData.singularImageEquiv : HQ (B.fiber D).X 1 ≃ₗ[ℚ]
    LinearMap.range (B.toSingularH1 D) :=
  LinearEquiv.ofInjective (B.toSingularH1 D) (B.toSingularH1_injective D)

/-- The equivalence to the actual singular image is linear over the specified quadratic field,
with the restricted ambient quadratic action on that image. No alternative marking is chosen.
Source: Birkenhake–Lange, §§1.2, 12.1; van Geemen, LNM 1594, §5. -/
def CurveFactorData.singularImageKEquiv :
    WithJ (HQ (B.fiber D).X 1) ⟨(B.fiber D).W.J, (B.fiber D).W.J_sq⟩ ≃ₗ[QuadraticAlgebra ℚ (-3) 0]
      WithJ (LinearMap.range (B.toSingularH1 D))
        ⟨B.singularImageQuadratic D, B.singularImageQuadratic_sq D⟩ :=
  quadraticIntertwiner _ _ (B.singularImageEquiv D) (by
    intro u
    apply Subtype.ext
    exact B.toSingularH1_quadratic D u)

/-- Forgetting the quadratic scalars gives exactly the original singular injection.
Source: the construction `CurveFactorData.singularImageKEquiv`. -/
theorem CurveFactorData.singularImageKEquiv_val
    (u : WithJ (HQ (B.fiber D).X 1) ⟨(B.fiber D).W.J, (B.fiber D).W.J_sq⟩) :
    (WithJ.equiv ⟨B.singularImageQuadratic D, B.singularImageQuadratic_sq D⟩
      (B.singularImageKEquiv D u)).val =
        B.toSingularH1 D (WithJ.equiv ⟨(B.fiber D).W.J, (B.fiber D).W.J_sq⟩ u) := rfl

#print axioms CurveFactorData.singularImageQuadratic
#print axioms CurveFactorData.singularImageQuadratic_sq
#print axioms CurveFactorData.singularImageEquiv
#print axioms CurveFactorData.singularImageKEquiv
#print axioms CurveFactorData.singularImageKEquiv_val
end HodgeLean.Foundations.Program.G34Native
