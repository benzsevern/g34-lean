module

public import HodgeLean.Foundations.Motives.CorrespondenceExtendMapNaturality

@[expose] public section

/-! # Components of canonically extended complex maps
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- A retained component of the extended map is the original component through the canonical isomorphisms. -/
theorem extendMappedComplexHom_component
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) [F.Additive]
    {I J : Type*} {c : ComplexShape I} {c' : ComplexShape J} (e : c.Embedding c')
    {K : HomologicalComplex D c} {L : HomologicalComplex C c}
    (u : K ⟶ (F.mapHomologicalComplex c).obj L) {i : I} {j : J} (h : e.f i = j) :
    (K.extendXIso e h).inv ≫ (extendMappedComplexHom F e u).f j ≫
        F.map (L.extendXIso e h).hom = u.f i := by
  let E := HomologicalComplex.mapExtendCanonicalIso F L e
  let m := ((F.mapHomologicalComplex c).obj L).extendXIso e h
  have hn : E.inv.f j ≫ F.map (L.extendXIso e h).hom = m.hom := by
    apply (cancel_mono m.inv).mp
    rw [Category.assoc, ← HomologicalComplex.mapExtendCanonicalIso_hom_f F L e h]
    change (E.inv ≫ E.hom).f j = m.hom ≫ m.inv
    rw [Iso.inv_hom_id, HomologicalComplex.id_f, Iso.hom_inv_id]
  unfold extendMappedComplexHom
  simp only [HomologicalComplex.comp_f, Category.assoc]
  rw [hn, HomologicalComplex.extendMap_f u e h]
  simp only [m, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

end HodgeLean.Foundations.Motives
