module

public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalSectionsMap

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Extracting a global cycle section commutes with actual maps of the original sheaf complexes. -/
theorem extendedGlobalCycleSection_naturality (Y : TopCat.{0})
    {I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ} (f : I ⟶ J) (n : ℕ)
    (z : (TopCat.Sheaf.globalSectionsComplexInt Y
      (I.extend ComplexShape.embeddingUpNat)).cycles (n : ℤ)) :
    extendedGlobalCycleSection Y J n
      (HomologicalComplex.cyclesMap (extendedGlobalSectionsMap Y f) (n : ℤ) z) =
    (f.f n).hom.app (op ⊤) (extendedGlobalCycleSection Y I n z) := by
  have he := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (extendedGlobalSectionsMap Y f) (n : ℤ)) z
  change (TopCat.Sheaf.globalSectionsComplexInt Y
    (J.extend ComplexShape.embeddingUpNat)).iCycles (n : ℤ)
      (HomologicalComplex.cyclesMap (extendedGlobalSectionsMap Y f) (n : ℤ) z) =
    ((HomologicalComplex.extendMap f ComplexShape.embeddingUpNat).f (n : ℤ)).hom.app (op ⊤)
      ((TopCat.Sheaf.globalSectionsComplexInt Y
        (I.extend ComplexShape.embeddingUpNat)).iCycles (n : ℤ) z) at he
  unfold extendedGlobalCycleSection
  rw [he, HomologicalComplex.extendMap_f f ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl]
  exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg (fun u => u.hom)
        (J.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).inv_hom_id) (op ⊤))
      ((f.f n).hom.app (op ⊤)
        (((I.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).hom.hom.app (op ⊤))
          ((TopCat.Sheaf.globalSectionsComplexInt Y
            (I.extend ComplexShape.embeddingUpNat)).iCycles (n : ℤ) z)))

end HodgeLean.Foundations.Motives
