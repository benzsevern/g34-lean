module

public import HodgeConjecture.Definitions.AlgebraicTopology.Support.CohomologyFlasqueModel

@[expose] public section

/-! The literal degree-zero component of an extended augmentation. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Extending a natural-indexed augmentation retains its degree-zero component through the canonical term isomorphism.
Source: Mathlib HomologicalComplex.extendSingleIso_inv_f and HomologicalComplex.extendMap_f. -/
theorem extendedAugmentation_component
    {C : Type*} [Category* C] [Abelian C] {F : C}
    (K : CochainComplex C ℕ)
    (ι : (HomologicalComplex.single C (.up ℕ) 0).obj F ⟶ K) :
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 F).inv ≫
      ((HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat F 0 0 rfl).inv ≫
        HomologicalComplex.extendMap ι ComplexShape.embeddingUpNat).f 0 =
    (HomologicalComplex.singleObjXSelf (.up ℕ) 0 F).inv ≫ ι.f 0 ≫
      (K.extendXIso ComplexShape.embeddingUpNat (i := 0) rfl).inv := by
  rw [HomologicalComplex.comp_f, HomologicalComplex.extendSingleIso_inv_f]
  erw [HomologicalComplex.extendMap_f ι ComplexShape.embeddingUpNat
    (i := 0) (i' := 0) rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

#print axioms extendedAugmentation_component
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
