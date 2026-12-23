module
-- shake: keep-all

public import HodgeLean.Foundations.AbelianQuotient.ScaledProjectorProofs

/-!
Implication from a scaled period projector to the embedded image, complementary
kernel and addition isogeny.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.AbelianQuotient

/-- Transport the scaled square from integral periods to the algebraic numerator.
Source: `spec_abelianEndAction_injective` and `abelianPeriod_injective`. -/
theorem hom_square_of_lattice_square
    {A : Variety} (f : Hom A A)
    (φ : abelianPeriodLattice A.X →+ abelianPeriodLattice A.X)
    (hφ : ∀ x l, abelianPeriod A.X (homPullback f.hom 1 x) l =
      abelianPeriod A.X x (φ l))
    (N : ℕ) (hsq : ∀ l, φ (φ l) = N • φ l) :
    f.hom ≫ f.hom = f.hom ^ (N : ℤ) :=
  hom_square_of_lattice_square_aux f φ hφ N hsq

example
    {A : Variety} (f : Hom A A)
    (φ : abelianPeriodLattice A.X →+ abelianPeriodLattice A.X)
    (hφ : ∀ x l, abelianPeriod A.X (homPullback f.hom 1 x) l =
      abelianPeriod A.X x (φ l))
    (N : ℕ) (hsq : ∀ l, φ (φ l) = N • φ l) :
    f.hom ≫ f.hom = f.hom ^ (N : ℤ) :=
  hom_square_of_lattice_square f φ hφ N hsq

/-- The image factor is a multiplication retraction, with an addition isogeny from the two images.
Source: `addition_isogeny_of_retraction` and `complement_image_comp_retraction`. -/
theorem projector_image_retraction_addition
    {A : Variety} (f : Hom A A) (N : ℕ) (hN : 0 < N)
    (hsq : f.hom ≫ f.hom = f.hom ^ (N : ℤ)) :
    let S := imageSubvariety f
    S.inclusion.hom ≫ (projectorImageFactor f).hom = (multiplication S.B N).hom ∧
      ccm2_IsogenyOnPoints (additionMap S (imageSubvariety (projectorDifference f N))) :=
  projector_image_retraction_addition_aux f N hN hsq

example
    {A : Variety} (f : Hom A A) (N : ℕ) (hN : 0 < N)
    (hsq : f.hom ≫ f.hom = f.hom ^ (N : ℤ)) :
    let S := imageSubvariety f
    S.inclusion.hom ≫ (projectorImageFactor f).hom = (multiplication S.B N).hom ∧
      ccm2_IsogenyOnPoints (additionMap S (imageSubvariety (projectorDifference f N))) :=
  projector_image_retraction_addition f N hN hsq

/-- The period inclusions of the two scheme images give the integral eigenlattice and kernel.
Source: `spec_abelianHom_analyticRepresentation`, `analytic_lattice_map_eq`, and `projectorLattice_eq_saturation`. -/
theorem projector_image_inclusion_periods
    {A : Variety} (f : Hom A A)
    (φ : abelianPeriodLattice A.X →+ abelianPeriodLattice A.X)
    (hφ : ∀ x l, abelianPeriod A.X (homPullback f.hom 1 x) l =
      abelianPeriod A.X x (φ l))
    (N : ℕ) (hsq : ∀ l, φ (φ l) = N • φ l)
    (hN : 0 < N) :
    let S := imageSubvariety f
    let T := imageSubvariety (projectorDifference f N)
    (∃ i : abelianPeriodLattice S.B.X →+ abelianPeriodLattice A.X,
      (∀ x l, abelianPeriod S.B.X (homPullback S.inclusion.hom 1 x) l =
        abelianPeriod A.X x (i l)) ∧
      Set.range i = {l | φ l = N • l}) ∧
    (∃ i : abelianPeriodLattice T.B.X →+ abelianPeriodLattice A.X,
      (∀ x l, abelianPeriod T.B.X (homPullback T.inclusion.hom 1 x) l =
        abelianPeriod A.X x (i l)) ∧
      Set.range i = {l | φ l = 0}) :=
  projector_image_inclusion_periods_aux f φ hφ N hsq hN

example
    {A : Variety} (f : Hom A A)
    (φ : abelianPeriodLattice A.X →+ abelianPeriodLattice A.X)
    (hφ : ∀ x l, abelianPeriod A.X (homPullback f.hom 1 x) l =
      abelianPeriod A.X x (φ l))
    (N : ℕ) (hsq : ∀ l, φ (φ l) = N • φ l)
    (hN : 0 < N) :
    let S := imageSubvariety f
    let T := imageSubvariety (projectorDifference f N)
    (∃ i : abelianPeriodLattice S.B.X →+ abelianPeriodLattice A.X,
      (∀ x l, abelianPeriod S.B.X (homPullback S.inclusion.hom 1 x) l =
        abelianPeriod A.X x (i l)) ∧
      Set.range i = {l | φ l = N • l}) ∧
    (∃ i : abelianPeriodLattice T.B.X →+ abelianPeriodLattice A.X,
      (∀ x l, abelianPeriod T.B.X (homPullback T.inclusion.hom 1 x) l =
        abelianPeriod A.X x (i l)) ∧
      Set.range i = {l | φ l = 0}) :=
  projector_image_inclusion_periods f φ hφ N hsq hN

end HodgeLean.Foundations.AbelianQuotient
