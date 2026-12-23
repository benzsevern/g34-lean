module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ExtClassRepresentativeLift

@[expose] public section

/-! Composition of actual Ext classes with coefficient augmentations. -/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory CochainComplex
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- A coefficient augmentation can be applied before taking an actual Yoneda product without changing that product.
Source: Mathlib CategoryTheory.ShiftedHom.comp_assoc. -/
theorem ext_comp_augmentation
    {C : Type*} [Category* C] [Abelian C] [HasExt.{0} C] [HasDerivedCategory C]
    {P Q F : C} (I : CochainComplex C ℤ)
    (ι : (CochainComplex.singleFunctor C 0).obj F ⟶ I)
    (a b c : ℕ) (h : a + b = c)
    (x : Abelian.Ext.{0} P Q a) (y : Abelian.Ext.{0} Q F b) :
    (x.comp y h).hom ≫ (CategoryTheory.shiftFunctor _ (c : ℤ)).map (DerivedCategory.Q.map ι) =
      x.hom.comp (y.hom ≫ (CategoryTheory.shiftFunctor _ (b : ℤ)).map
        (DerivedCategory.Q.map ι)) (by omega) := by
  rw [Abelian.Ext.comp_hom]
  simpa only [ShiftedHom.comp_mk₀] using
    (ShiftedHom.comp_assoc x.hom y.hom
      (ShiftedHom.mk₀ (0 : ℤ) rfl (DerivedCategory.Q.map ι))
      (by omega : (b : ℤ) + (a : ℤ) = (c : ℤ))
      (zero_add (b : ℤ)) (by omega : (0 : ℤ) + (b : ℤ) + (a : ℤ) = (c : ℤ)))

#print axioms ext_comp_augmentation
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
