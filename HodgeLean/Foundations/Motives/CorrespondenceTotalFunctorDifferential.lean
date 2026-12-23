module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import HodgeLean.Foundations.Motives.CorrespondenceTotalFunctorOrZero

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The total comparison commutes with the signed bicomplex differential. -/
theorem additiveFunctorTotalComponentIso_inv_d {C D : Type*} {I₁ I₂ J : Type}
    [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] [PreservesColimitsOfSize.{0, 0} F]
    {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} (c : ComplexShape J)
    [DecidableEq J] [TotalComplexShape c₁ c₂ c]
    (K : HomologicalComplex₂ C c₁ c₂) [K.HasTotal c]
    [HomologicalComplex₂.HasTotal
      (((F.mapHomologicalComplex c₂).mapHomologicalComplex c₁).obj K) c]
    (j j' : J) :
    (additiveFunctorTotalComponentIso F c K j).inv ≫ F.map ((K.total c).d j j') =
      (HomologicalComplex₂.total
        (((F.mapHomologicalComplex c₂).mapHomologicalComplex c₁).obj K) c).d j j' ≫
          (additiveFunctorTotalComponentIso F c K j').inv := by
  let L : HomologicalComplex₂ D c₁ c₂ :=
    ((F.mapHomologicalComplex c₂).mapHomologicalComplex c₁).obj K
  apply HomologicalComplex₂.total.hom_ext
  intro i₁ i₂ h
  rw [← Category.assoc, additiveFunctorTotalComponentIso_ι_inv,
    ← F.map_comp]
  change F.map (K.ιTotal c i₁ i₂ j h ≫ (K.D₁ c j j' + K.D₂ c j j')) =
    L.ιTotal c i₁ i₂ j h ≫ (L.D₁ c j j' + L.D₂ c j j') ≫
      (additiveFunctorTotalComponentIso F c K j').inv
  simp only [Preadditive.comp_add, Preadditive.add_comp,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc, F.map_add]
  change F.map (ComplexShape.ε₁ c₁ c₂ c (i₁, i₂) •
      ((K.d i₁ (c₁.next i₁)).f i₂ ≫ K.ιTotalOrZero c (c₁.next i₁) i₂ j')) +
    F.map (ComplexShape.ε₂ c₁ c₂ c (i₁, i₂) •
      ((K.X i₁).d i₂ (c₂.next i₂) ≫ K.ιTotalOrZero c i₁ (c₂.next i₂) j')) =
    (ComplexShape.ε₁ c₁ c₂ c (i₁, i₂) •
      (F.map ((K.d i₁ (c₁.next i₁)).f i₂) ≫ L.ιTotalOrZero c (c₁.next i₁) i₂ j')) ≫
      (additiveFunctorTotalComponentIso F c K j').inv +
    (ComplexShape.ε₂ c₁ c₂ c (i₁, i₂) •
      (F.map ((K.X i₁).d i₂ (c₂.next i₂)) ≫ L.ιTotalOrZero c i₁ (c₂.next i₂) j')) ≫
      (additiveFunctorTotalComponentIso F c K j').inv
  simp only [Functor.map_units_smul, F.map_comp, Linear.units_smul_comp, Category.assoc]
  rw [additiveFunctorTotalComponentIso_ιOrZero_inv,
    additiveFunctorTotalComponentIso_ιOrZero_inv]

end HodgeLean.Foundations.Motives
