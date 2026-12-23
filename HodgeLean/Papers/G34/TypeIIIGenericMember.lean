module

public import HodgeLean.Papers.G34.TypeIIIGenericMemberProofs

public section

/-! # A generic Type III sixfold for G34

The statement supplies a member with the group equality used in Corollary
`cor:typeIII`. Its data is one polarized abelian variety with coordinates on
its own rational cohomology.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped CategoryTheory.MonObj TensorProduct Quaternion
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
open HodgeLean.Foundations.Program.G32Native
open HodgeLean.Foundations.Program.GeneralTypeIII (pelGenericGroup)

namespace HodgeLean.Papers.G34

/-- There is a polarized abelian sixfold of type III with the generic Hodge
group, in a basis of its own rational degree-one cohomology.
Source: G34, Hexagon v1.5, Corollary `cor:typeIII`, TeX lines 632–639;
Abdulali, Internat. J. Math. 10 (1999), §§2.5 and 4 and Example 5.1. -/
theorem typeIII_generic_member_exists :
    ∃ (A : Over (Spec ↧ℂ)) (group : GrpObj A),
      letI := group
      ∃ (comm : IsCommMonObj A) (integral : IsIntegral A.left)
        (smooth : Smooth A.hom) (projective : IsProjective A.hom),
        letI := comm
        letI := integral
        letI := smooth
        letI := projective
        letI := (torusCohomology_cupProductOf A).finite
        ∃ (pol : HQ A 2) (G : TypeIIIPolarizedSixfold A pol)
          (n : ℕ) (basis : Module.Basis (Fin n) ℚ (HQ A 1)),
          g2_hodgeGroup
            (abelianVarietyCohomologyOf (finiteBetti_abelian A)
              (spec_bettiDeRhamIso_abelian A) (hodgeDecomposition_of_abelian A)
              (torusCohomology_cupProductOf A)).weight1.H
            (abelianVarietyCohomologyOf (finiteBetti_abelian A)
              (spec_bettiDeRhamIso_abelian A) (hodgeDecomposition_of_abelian A)
              (torusCohomology_cupProductOf A)).weight1.isInternal basis =
          pelGenericGroup
            (LinearMap.toMatrix₂ (Algebra.TensorProduct.basis ℂ basis)
              (Algebra.TensorProduct.basis ℂ basis)
              ((polarizationForm (torusCohomology_cupProductOf A) G.nondegenerate).baseChange ℂ))
            (Set.range fun i : Fin 4 =>
              LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ basis)
                (Algebra.TensorProduct.basis ℂ basis)
                ((abelianEnd0Action A
                  (G.endomorphisms.toAlgHom
                    (QuaternionAlgebra.basisOneIJK (-3 : ℚ) 0 G.b i))).unop.baseChange ℂ)) :=
  TypeIIIGenericMemberProofs.typeIII_generic_member_exists_aux

#print axioms typeIII_generic_member_exists

end HodgeLean.Papers.G34
