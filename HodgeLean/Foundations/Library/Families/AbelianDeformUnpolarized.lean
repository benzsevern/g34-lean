module

public import HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarizedProofs

/-! # Marked smooth proper deformations of abelian schemes

The vanishing statement starts from a small extension supported at a
rational point and computes the obstruction on the given atlas.
Gluing yields a marked smooth proper scheme lift for the group-law step.
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped MonoidalCategory CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized

open AbelianDeformGluing

universe u

/-- If the extension ideal is killed by the ideal of a rational point,
every degree-two representative of the triple-overlap defect has zero class.
The differential of doubling acts by two on the invariant tangent factor,
and its pullback acts by four on degree-two structure sheaf cohomology.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem abelian_scheme_obstruction_eq_zero
    {k R' R : Type u} [Field k] [CharZero k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    {K : X.left.OrderedAffineCover} (A : LiftAtlas (π : R' →+* R) X.hom K)
    (e : A.Transitions) :
    let C := derivationCech
      (X.hom ≫ Spec.map (CommRingCat.ofHom (π : R' →+* R))) (RingHom.ker (π : R' →+* R)) K
    ∀ z : C.cycles 2, e.RepresentsDefect z → (C.homologyπ 2).hom z = 0 :=
  abelian_scheme_obstruction_eq_zero_aux π ρ hπ hsmall X A e

/-- A small extension supported at a rational point gives a smooth proper
scheme lift of the abelian scheme with its specified reduction square.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem exists_smooth_proper_lift_of_abelianScheme
    {k R' R : Type u} [Field k] [CharZero k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom] :
    ∃ L : MarkedSmoothLift X.hom (π : R' →+* R), IsProper L.g :=
  exists_smooth_proper_lift_of_abelianScheme_aux π ρ hπ hsmall X

#print axioms abelian_scheme_obstruction_eq_zero
#print axioms exists_smooth_proper_lift_of_abelianScheme

end HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized
