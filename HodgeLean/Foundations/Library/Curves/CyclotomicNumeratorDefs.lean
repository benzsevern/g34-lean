module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedSupplierProjectorsDefs
public import HodgeLean.Foundations.Library.Curves.JacobianIntegralDeckSumDefs
public import HodgeLean.Foundations.Library.Curves.JacobianDeckAssignmentDefs

/-! # The cyclotomic numerator of a subgroup character on any Galois cover

The integral deck sum of `cyclotomicCoefficient H χ` on the Jacobian of the cover, as an
endomorphism of the abelian variety.
-/

@[expose] public section

noncomputable section
open HodgeLean.Adapters HodgeLean.RealDefs
open scoped CategoryTheory.MonObj Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native

/-- The algebraic numerator of the primitive cyclic projector of `χ` on the Jacobian of a
Galois cover: the integral deck sum with the cyclotomic coefficients of `χ`, extended by zero
off `H`.
Source: G34 v1.5, §4.1 (`P_χ` is cut out by a rational idempotent of `ℚ[H′]`) and
Proposition 4.6, Step 2 (`N_0 e′ ∈ ℤ[G]`), checked against source;
`curveJacobianIntegralDeckSum` and `MarkedSupplierProjectors.cyclotomicCoefficient`. -/
def GaloisCurveCover.cyclotomicNumerator {G : Type} [Group G] [Fintype G] {r : ℕ}
    (D : GaloisCurveCover G r) (H : Subgroup G) (χ : H →* ℂˣ) :
    AbelianQuotient.Hom (curveJacobian D.C) (curveJacobian D.C) :=
  let f := curveJacobianIntegralDeckSum D.C (MarkedSupplierProjectors.cyclotomicCoefficient H χ)
    (curveJacobianAlgebraicDeck D.C D.holomorphic_action)
  ⟨f.hom, f.isMonHom⟩

example {G : Type} [Group G] [Fintype G] {r : ℕ}
    (D : GaloisCurveCover G r) (H : Subgroup G) (χ : H →* ℂˣ) :
    (D.cyclotomicNumerator H χ).hom =
      (curveJacobianIntegralDeckSum D.C (MarkedSupplierProjectors.cyclotomicCoefficient H χ)
        (curveJacobianAlgebraicDeck D.C D.holomorphic_action)).hom := rfl

end HodgeLean.Foundations.Program.G34Native
