module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamComplexPullback

@[expose] public section

/-! # Mapping form-degree truncations
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- Additive functors commute with truncation by a complex-shape embedding. -/
def mapStupidTruncCanonicalIso
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) [F.Additive]
    {I J : Type*} {c : ComplexShape I} {c' : ComplexShape J}
    (K : HomologicalComplex C c') (e : c.Embedding c') [e.IsRelIff] :
    (F.mapHomologicalComplex c').obj (K.stupidTrunc e) ≅
      ((F.mapHomologicalComplex c').obj K).stupidTrunc e :=
  HomologicalComplex.mapExtendCanonicalIso F (K.restriction e) e

set_option backward.isDefEq.respectTransparency false in
/-- The truncation comparison preserves the literal inclusion into the complex. -/
theorem mapStupidTruncCanonicalIso_inclusion
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) [F.Additive]
    {I J : Type*} {c : ComplexShape I} {c' : ComplexShape J}
    (K : HomologicalComplex C c') (e : c.Embedding c') [e.IsTruncGE] :
    (F.mapHomologicalComplex c').map (HomologicalComplex.stupidTruncInclusion K e) =
      (mapStupidTruncCanonicalIso F K e).hom ≫
        HomologicalComplex.stupidTruncInclusion ((F.mapHomologicalComplex c').obj K) e := by
  apply HomologicalComplex.Hom.ext
  funext j
  by_cases hj : ∃ i, e.f i = j
  · obtain ⟨i, rfl⟩ := hj
    simp only [Functor.mapHomologicalComplex_map_f, HomologicalComplex.comp_f,
      HomologicalComplex.stupidTruncInclusion_f K e (i := i) rfl,
      HomologicalComplex.stupidTruncInclusion_f ((F.mapHomologicalComplex c').obj K) e
        (i := i) rfl, mapStupidTruncCanonicalIso,
      HomologicalComplex.mapExtendCanonicalIso_hom_f F (K.restriction e) e (i := i) rfl,
      HomologicalComplex.stupidTruncXIso, eqToIso_refl, Iso.trans_hom, Iso.refl_hom, Category.comp_id,
      Category.assoc]
    change F.map ((K.restriction e).extendXIso e (i := i) rfl).hom =
      F.map ((K.restriction e).extendXIso e (i := i) rfl).hom ≫
        (((F.mapHomologicalComplex c).obj (K.restriction e)).extendXIso e (i := i) rfl).inv ≫
        (((F.mapHomologicalComplex c).obj (K.restriction e)).extendXIso e (i := i) rfl).hom
    rw [Iso.inv_hom_id, Category.comp_id]
  · exact (F.map_isZero (K.isZero_stupidTrunc_X e j (by simpa using hj))).eq_of_src _ _

end HodgeLean.Foundations.Motives
