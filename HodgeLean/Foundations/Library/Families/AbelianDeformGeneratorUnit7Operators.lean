module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7OperatorsProofs

/-! Degree-one endomorphism operators on the closed fibre of a marked abelian scheme.
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGenerator

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "BC[" ρ "]" => Over.pullback (σ[AlgHom.toRingHom ρ])

/-- The coherent pullback and Lie differential use the same closed fibre.
The two maps respect identity, composition and pointwise addition.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem degreeOne_endomorphism_operators
    {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] (ρ : R →ₐ[k] k)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    (K₀ : (BC[ρ].obj X).left.OrderedAffineCover) :
    Nonempty (DegreeOneEndomorphismOperators ρ X K₀) :=
  degreeOne_endomorphism_operators_aux ρ X K₀

#print axioms degreeOne_endomorphism_operators

end HodgeLean.Foundations.Library.Families.AbelianDeformGenerator
