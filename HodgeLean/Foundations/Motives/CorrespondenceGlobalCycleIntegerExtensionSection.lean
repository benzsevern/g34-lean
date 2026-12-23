module

public import HodgeLean.Foundations.Motives.CorrespondenceGlobalCycleIntegerExtension

@[expose] public section

/-! # Sections of actual integer-extended global cocycles
-/
noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Integer extension and the actual global-sections comparison preserve the original cocycle section. -/
theorem globalCycleIntegerExtension_section (Y : TopCat.{0})
    (I : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (n : ℕ)
    (z : (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).mapHomologicalComplex
      (.up ℕ)).obj I).cycles n) :
    extendedGlobalCycleSection Y I n (globalCycleIntegerExtension Y I n z) =
      ((((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).mapHomologicalComplex
        (.up ℕ)).obj I).iCycles n) z := by
  let G := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y
  let C := (G.mapHomologicalComplex (.up ℕ)).obj I
  let e := HomologicalComplex.mapExtendCanonicalIso G I ComplexShape.embeddingUpNat
  let w := (C.extendCyclesIso ComplexShape.embeddingUpNat (j := n) rfl).inv z
  have h₁ := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i e.inv (n : ℤ)) w
  have h₂ := ConcreteCategory.congr_hom
    (C.extendCyclesIso_inv_iCycles ComplexShape.embeddingUpNat (j := n) rfl) z
  have he : e.hom.f (n : ℤ) ≫ e.inv.f (n : ℤ) = 𝟙 _ := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
      congrArg (fun f => f.f (n : ℤ)) e.hom_inv_id
  have hcomp : e.inv.f (n : ℤ) ≫ G.map (I.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).hom =
      (C.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).hom := by
    apply (cancel_epi (e.hom.f (n : ℤ))).mp
    rw [← Category.assoc, he, Category.id_comp]
    change G.map (I.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).hom =
      (HomologicalComplex.mapExtendCanonicalIso G I ComplexShape.embeddingUpNat).hom.f (n : ℤ) ≫ _
    rw [HomologicalComplex.mapExtendCanonicalIso_hom_f G I ComplexShape.embeddingUpNat (i := n) (j := (n : ℤ)) rfl]
    dsimp only [C]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (G.map (I.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).hom)
    ((TopCat.Sheaf.globalSectionsComplexInt Y (I.extend ComplexShape.embeddingUpNat)).iCycles
      (n : ℤ) (HomologicalComplex.cyclesMap e.inv (n : ℤ) w)) = C.iCycles n z
  exact (congrArg (G.map (I.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).hom) h₁).trans
    ((congrArg (fun v => (G.map (I.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).hom)
      (e.inv.f (n : ℤ) v)) h₂).trans
        ((ConcreteCategory.congr_hom hcomp _).trans
          (ConcreteCategory.congr_hom
            (C.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).inv_hom_id (C.iCycles n z))))

end HodgeLean.Foundations.Motives
