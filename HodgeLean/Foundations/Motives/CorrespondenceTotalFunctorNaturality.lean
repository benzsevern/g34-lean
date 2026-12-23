module

public import HodgeLean.Foundations.Motives.CorrespondenceTotalFunctorIso

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The inverse totalization comparison is natural in maps of bicomplexes. -/
theorem additiveFunctorTotalComponentIso_inv_naturality {C D : Type*} {I₁ I₂ J : Type}
    [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] [PreservesColimitsOfSize.{0, 0} F]
    {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} (c : ComplexShape J)
    [DecidableEq J] [TotalComplexShape c₁ c₂ c]
    {K L : HomologicalComplex₂ C c₁ c₂} [K.HasTotal c] [L.HasTotal c]
    [HomologicalComplex₂.HasTotal
      (((F.mapHomologicalComplex c₂).mapHomologicalComplex c₁).obj K) c]
    [HomologicalComplex₂.HasTotal
      (((F.mapHomologicalComplex c₂).mapHomologicalComplex c₁).obj L) c]
    (φ : K ⟶ L) (j : J) :
    (additiveFunctorTotalComponentIso F c K j).inv ≫
      F.map ((HomologicalComplex₂.total.map φ c).f j) =
    (HomologicalComplex₂.total.map
      (((F.mapHomologicalComplex c₂).mapHomologicalComplex c₁).map φ) c).f j ≫
        (additiveFunctorTotalComponentIso F c L j).inv := by
  apply HomologicalComplex₂.total.hom_ext
  intro i₁ i₂ h
  rw [← Category.assoc, additiveFunctorTotalComponentIso_ι_inv, ← F.map_comp,
    HomologicalComplex₂.ιTotal_map]
  rw [← Category.assoc, HomologicalComplex₂.ιTotal_map, Category.assoc,
    additiveFunctorTotalComponentIso_ι_inv, F.map_comp]
  rfl

end HodgeLean.Foundations.Motives
