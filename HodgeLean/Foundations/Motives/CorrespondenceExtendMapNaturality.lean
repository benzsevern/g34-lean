module

public import HodgeLean.Foundations.Motives.CorrespondenceTruncationMap

@[expose] public section

/-! # Extending commuting complex-map squares
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- Extend a complex map whose target was obtained by applying an additive functor. -/
def extendMappedComplexHom
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) [F.Additive]
    {I J : Type*} {c : ComplexShape I} {c' : ComplexShape J} (e : c.Embedding c')
    {K : HomologicalComplex D c} {L : HomologicalComplex C c}
    (u : K ⟶ (F.mapHomologicalComplex c).obj L) :
    K.extend e ⟶ (F.mapHomologicalComplex c').obj (L.extend e) :=
  HomologicalComplex.extendMap u e ≫ (HomologicalComplex.mapExtendCanonicalIso F L e).inv

/-- Extension with the canonical comparison preserves a commuting square. -/
theorem extendMappedComplexHom_naturality
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) [F.Additive]
    {I J : Type*} {c : ComplexShape I} {c' : ComplexShape J} (e : c.Embedding c')
    {K₀ K₁ : HomologicalComplex D c} {L₀ L₁ : HomologicalComplex C c}
    (v : K₀ ⟶ K₁) (w : L₀ ⟶ L₁)
    (u₀ : K₀ ⟶ (F.mapHomologicalComplex c).obj L₀)
    (u₁ : K₁ ⟶ (F.mapHomologicalComplex c).obj L₁)
    (h : v ≫ u₁ = u₀ ≫ (F.mapHomologicalComplex c).map w) :
    HomologicalComplex.extendMap v e ≫ extendMappedComplexHom F e u₁ =
      extendMappedComplexHom F e u₀ ≫
        (F.mapHomologicalComplex c').map (HomologicalComplex.extendMap w e) := by
  apply (cancel_mono (HomologicalComplex.mapExtendCanonicalIso F L₁ e).hom).mp
  unfold extendMappedComplexHom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [HomologicalComplex.mapExtendCanonicalIso_naturality F L₀ e w,
    Iso.inv_hom_id_assoc]
  simpa only [HomologicalComplex.extendMap_comp] using
    congrArg (fun z => HomologicalComplex.extendMap z e) h

end HodgeLean.Foundations.Motives
