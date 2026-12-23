module

public import HodgeLean.Foundations.Motives.CorrespondenceTotalFunctorNaturality

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The totalization isomorphism is natural in maps of bicomplexes. -/
theorem additiveFunctorTotalIso_naturality {C D : Type*} {I₁ I₂ J : Type}
    [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] [PreservesColimitsOfSize.{0, 0} F]
    {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} (c : ComplexShape J)
    [DecidableEq J] [TotalComplexShape c₁ c₂ c]
    {K L : HomologicalComplex₂ C c₁ c₂} [K.HasTotal c] [L.HasTotal c]
    [HomologicalComplex₂.HasTotal
      (((F.mapHomologicalComplex c₂).mapHomologicalComplex c₁).obj K) c]
    [HomologicalComplex₂.HasTotal
      (((F.mapHomologicalComplex c₂).mapHomologicalComplex c₁).obj L) c]
    (φ : K ⟶ L) :
    (F.mapHomologicalComplex c).map (HomologicalComplex₂.total.map φ c) ≫
      (additiveFunctorTotalIso F c L).hom =
    (additiveFunctorTotalIso F c K).hom ≫ HomologicalComplex₂.total.map
      (((F.mapHomologicalComplex c₂).mapHomologicalComplex c₁).map φ) c := by
  apply HomologicalComplex.Hom.ext
  funext j
  change F.map ((HomologicalComplex₂.total.map φ c).f j) ≫
      (additiveFunctorTotalComponentIso F c L j).hom =
    (additiveFunctorTotalComponentIso F c K j).hom ≫
      (HomologicalComplex₂.total.map
        (((F.mapHomologicalComplex c₂).mapHomologicalComplex c₁).map φ) c).f j
  apply (cancel_epi (additiveFunctorTotalComponentIso F c K j).inv).mp
  apply (cancel_mono (additiveFunctorTotalComponentIso F c L j).inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc]
  exact additiveFunctorTotalComponentIso_inv_naturality F c φ j

end HodgeLean.Foundations.Motives
