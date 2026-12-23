module

public import HodgeLean.Foundations.Library.Families.AbelianDeformAffineProofs

/-!
# Affine chart and overlap lifting

A surjection of commutative rings with square-zero kernel supplies standard-smooth affine
chart lifts and lifts the prescribed isomorphism between the reductions of two smooth charts.
The scheme gluing step uses these affine data on a cover and its overlaps.
-/

public section

open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformAffine

/-- Lift a standard-smooth affine chart along a square-zero base extension, with an
identification of its base change with the given chart.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem exists_standardSmooth_lift_of_squareZero
    {R' R A : Type} [CommRing R'] [CommRing R] [CommRing A]
    [Algebra R' R] [Algebra R A] [Algebra.IsStandardSmooth R A]
    (hπ : Function.Surjective (algebraMap R' R))
    (hI : RingHom.ker (algebraMap R' R) * RingHom.ker (algebraMap R' R) = ⊥) :
    ∃ (A' : Type) (r : CommRing A'),
      letI : CommRing A' := r
      ∃ a : Algebra R' A',
        letI : Algebra R' A' := a
        Algebra.IsStandardSmooth R' A' ∧ Nonempty ((R ⊗[R'] A') ≃ₐ[R] A) :=
  exists_standardSmooth_lift_of_squareZero_aux hπ hI

universe u

/-- Lift the standard-smooth algebra of a scheme chart in its own universe.
Source: G34 v1.5 §2.1 (moduli setting, checked against source) 4 (affine calculation via
`Algebra.StandardSmoothLift.baseChangeEquiv` followed by the Jacobian unit criterion). -/
theorem exists_standardSmooth_lift_of_squareZero_universe
    {R' R A : Type u} [CommRing R'] [CommRing R] [CommRing A]
    [Algebra R' R] [Algebra R A] [Algebra.IsStandardSmooth R A]
    (hπ : Function.Surjective (algebraMap R' R))
    (hI : RingHom.ker (algebraMap R' R) * RingHom.ker (algebraMap R' R) = ⊥) :
    ∃ (A' : Type u) (r : CommRing A'),
      letI : CommRing A' := r
      ∃ a : Algebra R' A',
        letI : Algebra R' A' := a
        Algebra.IsStandardSmooth R' A' ∧ Nonempty ((R ⊗[R'] A') ≃ₐ[R] A) :=
  exists_standardSmooth_lift_of_squareZero_universe_aux hπ hI

/-- Lift a specified isomorphism of overlap reductions, expressed using base change along
the given surjection. Compatibility is tested on the generators `1 ⊗ₜ x` over `R`.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem exists_affine_overlap_lift_iso_of_squareZero
    {R' R B' C' : Type u} [CommRing R'] [CommRing R] [CommRing B'] [CommRing C']
    [Algebra R' R] [Algebra R' B'] [Algebra R' C']
    [Algebra.Smooth R' B'] [Algebra.Smooth R' C']
    (hπ : Function.Surjective (algebraMap R' R))
    (hI : RingHom.ker (algebraMap R' R) * RingHom.ker (algebraMap R' R) = ⊥)
    (e : (R ⊗[R'] B') ≃ₐ[R] (R ⊗[R'] C')) :
    ∃ f : B' ≃ₐ[R'] C', ∀ x : B', e (1 ⊗ₜ[R'] x) = 1 ⊗ₜ[R'] f x :=
  exists_affine_overlap_lift_iso_of_squareZero_aux hπ hI e

#print axioms exists_standardSmooth_lift_of_squareZero
#print axioms exists_standardSmooth_lift_of_squareZero_universe
#print axioms exists_affine_overlap_lift_iso_of_squareZero

end HodgeLean.Foundations.Library.Families.AbelianDeformAffine
