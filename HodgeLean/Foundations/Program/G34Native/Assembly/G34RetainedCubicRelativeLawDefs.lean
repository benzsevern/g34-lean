module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativeGroupLawGrpObj
public import Mathlib.Basic.Complex.Basic

/-! # Transport of the relative law along a fibre isomorphism -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

/-- Transport through the group object over the base. Its multiplication
uses the tensor square of the inverse comparison in the slice category.
Source: Mathlib, `GrpObj.ofIso` and `MonObj.ofIso` (checked against source). -/
def transportFibreLaw {R : Type} [CommRing R] {X Y : Scheme}
    {f : X ⟶ Spec ↧R} {g : Y ⟶ Spec ↧R}
    (L : RelativeGroupLaw R f) (e : X ≅ Y) (he : e.hom ≫ g = f) :
    RelativeGroupLaw R g :=
  letI := L.grpObjOverMk
  letI := GrpObj.ofIso (Over.isoMk (f := Over.mk f) (g := Over.mk g) e he)
  relativeGroupLawOfGrpObj R g

/-- The transported unit is the image of the original unit through the comparison.
Source: Mathlib, `MonObj.ofIso` (checked against source). -/
theorem transportFibreLaw_one {R : Type} [CommRing R] {X Y : Scheme}
    {f : X ⟶ Spec ↧R} {g : Y ⟶ Spec ↧R}
    (L : RelativeGroupLaw R f) (e : X ≅ Y) (he : e.hom ≫ g = f) :
    ((transportFibreLaw L e he).one (𝟙 _)).1 = (L.one (𝟙 _)).1 ≫ e.hom := by
  change 𝟙 _ ≫ ((L.one (𝟙 _)).1 ≫ e.hom) = _
  exact Category.id_comp _

example : ((transportFibreLaw (trivialRelativeGroupLaw ℂ) (Iso.refl (Spec ↧ℂ))
    (Category.id_comp _)).one (𝟙 _)).1 = 𝟙 _ := by
  rw [transportFibreLaw_one]
  exact Category.comp_id _

#print axioms transportFibreLaw
#print axioms transportFibreLaw_one

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
