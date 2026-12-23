module

public import HodgeLean.Foundations.Program.G32Native.TypeIIIEndomorphismsProofs

public section

/-! # Rational endomorphisms from the generic Type III Hodge group

The statement turns a quaternion action with the generic Hodge group into the
exact endomorphism presentation used to construct a `GeneralPELMember`.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped CategoryTheory.MonObj TensorProduct Quaternion
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations

namespace HodgeLean.Foundations.Program.GeneralTypeIII

variable (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
  [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]

local instance : Module.Finite ℚ (HQ A 1) := (torusCohomology_cupProductOf A).finite

/-- A definite quaternion action on an abelian sixfold whose Hodge group is the
connected group of quaternion-linear polarization isometries is an isomorphism
onto the rational endomorphism algebra. The action is adjoint to quaternion
conjugation for the polarization form.
Source: G34, Hexagon v1.5, § Abelian sixfolds of type III, Corollary `cor:typeIII`,
TeX line 639; Abdulali, Internat. J. Math. 10 (1999), §4, p. 673 (the group),
and §2.5 (the endomorphism algebra of a generic fibre). -/
theorem typeIII_end0_of_generic_group
    (pol : HQ A 2) (hdim : TopologicalSpace.dim A.left = 6)
    (hpol : Symplectic.IsNondegenerate
      (polarizationVec (torusCohomology_cupProductOf A) pol))
    (b : ℚ) (hb : b < 0) (rho : ℍ[ℚ, -3, 0, b] →ₐ[ℚ] AbelianEnd0 A)
    (hadj : ∀ d x y,
      polarizationForm (torusCohomology_cupProductOf A) hpol
        ((abelianEnd0Action A (rho d)).unop x) y =
      polarizationForm (torusCohomology_cupProductOf A) hpol x
        ((abelianEnd0Action A (rho (star d))).unop y))
    {n : ℕ} (basis : Module.Basis (Fin n) ℚ (HQ A 1))
    (hGroup : g2_hodgeGroup
      (abelianVarietyCohomologyOf (finiteBetti_abelian A)
        (spec_bettiDeRhamIso_abelian A) (hodgeDecomposition_of_abelian A)
        (torusCohomology_cupProductOf A)).weight1.H
      (abelianVarietyCohomologyOf (finiteBetti_abelian A)
        (spec_bettiDeRhamIso_abelian A) (hodgeDecomposition_of_abelian A)
        (torusCohomology_cupProductOf A)).weight1.isInternal basis =
      pelGenericGroup
        (LinearMap.toMatrix₂ (Algebra.TensorProduct.basis ℂ basis)
          (Algebra.TensorProduct.basis ℂ basis)
          ((polarizationForm (torusCohomology_cupProductOf A) hpol).baseChange ℂ))
        (Set.range fun i : Fin 4 =>
          LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ basis)
            (Algebra.TensorProduct.basis ℂ basis)
            ((abelianEnd0Action A
              (rho (QuaternionAlgebra.basisOneIJK (-3 : ℚ) 0 b i))).unop.baseChange ℂ))) :
    Function.Bijective rho :=
  typeIII_end0_of_generic_group_aux A pol hdim hpol b hb rho hadj basis hGroup

#print axioms typeIII_end0_of_generic_group

end HodgeLean.Foundations.Program.GeneralTypeIII
