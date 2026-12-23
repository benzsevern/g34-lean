module
-- shake: keep-all

public import HodgeLean.Foundations.AbelianQuotient.ImageSubvariety
public import HodgeLean.Foundations.AbelianQuotient.QuotientConstruction
public import HodgeLean.Foundations.AbelianQuotient.Basic

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.AbelianQuotient

/-- Image factorization with the group structure of the actual scheme image.
Source: `canonical_image_abelian`. -/
def projectorImageFactor {A : Variety} (f : Hom A A) : Hom A (imageSubvariety f).B :=
  ⟨imageFactor f, (Classical.choose_spec (canonical_image_abelian f)).2.2.2.2.1⟩

example {A : Variety} (f : Hom A A) : Hom A (imageSubvariety f).B :=
  projectorImageFactor f

/-- The complementary numerator is multiplication by the scale minus the projector.
Source: the scaled projector identity, via `complementMap`. -/
def projectorDifference {A : Variety} (f : Hom A A) (N : ℕ) : Hom A A where
  hom := (multiplication A N).hom / f.hom
  mon := by
    rw [div_eq_mul_inv, Hom.mul_def]
    infer_instance

example {A : Variety} (f : Hom A A) (N : ℕ) : Hom A A :=
  projectorDifference f N

/-- Use the quotient model with a surjective integral period map.
Source: `exists_quotient_geometry`. -/
def latticeQuotientProjection {A : Variety} (S : Subvariety A) : Projection S :=
  Classical.choose (exists_quotient_geometry S)

example {A : Variety} (S : Subvariety A) : Projection S :=
  latticeQuotientProjection S

end HodgeLean.Foundations.AbelianQuotient
