module

public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

@[expose] public section

/-! # The actual preserved-homology comparison on cycle projections
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The actual preserved-homology isomorphism intertwines the two cycle-to-class projections. -/
theorem preservedHomologyIso_hom_cycleProjection {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (S : ShortComplex C) [S.HasHomology] [(S.map F).HasHomology] [F.PreservesLeftHomologyOf S] :
    (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
      (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
  let h := S.leftHomologyData
  rw [h.mapHomologyIso_eq F, h.mapCyclesIso_eq F]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.assoc, (h.map F).homologyπ_comp_homologyIso_hom]
  simp only [Category.assoc]
  change (h.map F).cyclesIso.hom ≫ F.map h.π ≫ F.map h.homologyIso.inv =
    (h.map F).cyclesIso.hom ≫ F.map h.cyclesIso.inv ≫ F.map S.homologyπ
  rw [← F.map_comp h.π h.homologyIso.inv, h.π_comp_homologyIso_inv, F.map_comp]

/-- The inverse preserved-homology comparison also intertwines the actual cycle projections. -/
theorem preservedHomologyIso_inv_cycleProjection {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (S : ShortComplex C) [S.HasHomology] [(S.map F).HasHomology] [F.PreservesLeftHomologyOf S] :
    F.map S.homologyπ ≫ (S.mapHomologyIso F).inv =
      (S.mapCyclesIso F).inv ≫ (S.map F).homologyπ := by
  rw [← cancel_epi (S.mapCyclesIso F).hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, ← preservedHomologyIso_hom_cycleProjection F S]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

end HodgeLean.Foundations.Motives
