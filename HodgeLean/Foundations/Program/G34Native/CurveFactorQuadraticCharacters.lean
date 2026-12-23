module

public import HodgeLean.Foundations.Program.G34Native.CurveFactorData

@[expose] public section

/-! # The retained quadratic action under the factor's H¹ marking -/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native
/-- Character transport intertwines a lattice operator with its dual operator.
Source: Bourbaki, Algebra, Ch. II, §2, transpose under a change of coordinates. -/
theorem markedCharacters_precomp {L M U : Type} [AddCommGroup L] [AddCommGroup M]
    [AddCommGroup U] [Module ℚ U] (e : L ≃+ M) (p : U ≃ₗ[ℚ] (M →+ ℚ))
    (φ : L →+ L) (u : U) (x : L) :
    (p.trans (markedCharacters e))
      ((p.symm.toLinearMap ∘ₗ b63g_precomp
        (e.toAddMonoidHom.comp (φ.comp e.symm.toAddMonoidHom)) ∘ₗ p.toLinearMap) u) x =
      (p.trans (markedCharacters e)) u (φ x) := by
  simp [markedCharacters, b63g_precomp]

variable {G : Type} [Group G] [Fintype G] {r : ℕ}
variable (D : GaloisCurveCover G r) (B : CurveFactorData D)
local instance : Module.Finite ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_finite (by simp)
local instance : Module.Free ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_free
local instance : Module.Finite ℤ (B.lattice D) :=
  Module.Finite.of_injective (B.lattice D).subtype Subtype.val_injective
local instance : Module.Free ℤ (B.lattice D) :=
  Module.Free.of_basis (Submodule.basisOfPid (Module.Free.chooseBasis ℤ
    (b3_periodLattice ℂ D.C)) (B.lattice D)).2

/-- The cohomological quadratic action is exactly precomposition by the retained operator
on the saturated cover periods. This equation uses the factor's original integral marking.
Source: Birkenhake–Lange, Complex Abelian Varieties, §§1.1–1.2, 12.1–12.2;
`b63g_modelOperator` and `b63g_modelMap`. -/
theorem CurveFactorData.h1_quadratic (u : HQ (B.fiber D).X 1) (x : B.lattice D) :
    B.h1 D ((B.fiber D).W.J u) x = B.h1 D u (B.operator D x) := by
  exact markedCharacters_precomp _ _ (B.operator D) u x

#print axioms markedCharacters_precomp

#print axioms CurveFactorData.h1_quadratic
end HodgeLean.Foundations.Program.G34Native
