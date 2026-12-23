module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafSheafifiedGlobalCycle
public import HodgeLean.Foundations.Motives.CorrespondencePresheafTensorGlobalSectionComparison
public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafGlobalSectionClosed
public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorGlobalCycleNaturality

@[expose] public section

/-! # Tensor comparison on actual sheafified global cocycles
-/
noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- The actual comparison takes a sheafified tensor cocycle to the tensor of the compared cocycles. -/
theorem additivePresheafTensorComparison_globalCycle (Y : TopCat.{0})
    (K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ)
    (I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ)
    (f : (additiveSheafificationComplexFunctor Y).obj K ⟶ I)
    (g : (additiveSheafificationComplexFunctor Y).obj L ⟶ J)
    (p q : ℕ) (a : (K.X p).obj (op ⊤)) (b : (L.X q).obj (op ⊤))
    (ha : (K.d p (p + 1)).app (op ⊤) a = 0)
    (hb : (L.d q (q + 1)).app (op ⊤) b = 0) :
    HomologicalComplex.cyclesMap
      (extendedGlobalSectionsMap Y (additivePresheafTensorComparison Y K L I J f g))
        ((p + q : ℕ) : ℤ)
      (presheafSheafifiedGlobalCycle Y (additiveTensorPresheafComplex Y K L) (p + q)
        (additiveTensorPresheafGlobalSection Y K L p q a b)
        (additiveTensorPresheafGlobalSection_closed Y K L p q a b ha hb)) =
    additiveSheafTensorGlobalCycle Y I J p q
      (HomologicalComplex.cyclesMap (extendedGlobalSectionsMap Y f) (p : ℤ)
        (presheafSheafifiedGlobalCycle Y K p a ha))
      (HomologicalComplex.cyclesMap (extendedGlobalSectionsMap Y g) (q : ℤ)
        (presheafSheafifiedGlobalCycle Y L q b hb)) := by
  apply (extendedGlobalCycleSectionAddEquiv Y (additiveSheafTensorComplex Y I J)
    (p + q)).injective
  apply Subtype.ext
  change extendedGlobalCycleSection Y (additiveSheafTensorComplex Y I J) (p + q) _ =
    extendedGlobalCycleSection Y (additiveSheafTensorComplex Y I J) (p + q) _
  rw [extendedGlobalCycleSection_naturality, additiveSheafTensorGlobalCycle_section,
    extendedGlobalCycleSection_naturality, extendedGlobalCycleSection_naturality]
  simp only [presheafSheafifiedGlobalCycle, extendedGlobalCycleOfSection_section]
  exact additivePresheafTensorComparison_globalSection Y K L I J f g p q a b

end HodgeLean.Foundations.Motives
