module

public import HodgeLean.Foundations.Motives.CorrespondenceTensorCycleHomologyNaturality
public import HodgeLean.Foundations.Motives.CorrespondenceSheafGlobalCohomologyTensorEvaluation

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The actual descended tensor product of global cohomology classes is natural in both complexes. -/
theorem additiveSheafGlobalCohomologyTensorProduct_naturality (Y : TopCat.{0})
    {I J I' J' : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ}
    (f : I ⟶ I') (g : J ⟶ J') (p q : ℕ)
    (α : (TopCat.Sheaf.globalSectionsComplexInt Y
      (I.extend ComplexShape.embeddingUpNat)).homology (p : ℤ))
    (β : (TopCat.Sheaf.globalSectionsComplexInt Y
      (J.extend ComplexShape.embeddingUpNat)).homology (q : ℤ)) :
    HomologicalComplex.homologyMap
      (extendedGlobalSectionsMap Y (additiveSheafTensorComplexMap Y f g)) ((p + q : ℕ) : ℤ)
      (additiveSheafGlobalCohomologyTensorProduct Y I J p q α β) =
    additiveSheafGlobalCohomologyTensorProduct Y I' J' p q
      (HomologicalComplex.homologyMap (extendedGlobalSectionsMap Y f) (p : ℤ) α)
      (HomologicalComplex.homologyMap (extendedGlobalSectionsMap Y g) (q : ℤ) β) := by
  obtain ⟨z, rfl⟩ := (AddCommGrpCat.epi_iff_surjective
    ((TopCat.Sheaf.globalSectionsComplexInt Y
      (I.extend ComplexShape.embeddingUpNat)).homologyπ (p : ℤ))).mp inferInstance α
  obtain ⟨w, rfl⟩ := (AddCommGrpCat.epi_iff_surjective
    ((TopCat.Sheaf.globalSectionsComplexInt Y
      (J.extend ComplexShape.embeddingUpNat)).homologyπ (q : ℤ))).mp inferInstance β
  rw [additiveSheafGlobalCohomologyTensorProduct_apply,
    additiveSheafTensorGlobalCycleHomologyBilinear_naturality,
    additiveComplex_homologyMap_homologyπ, additiveComplex_homologyMap_homologyπ,
    additiveSheafGlobalCohomologyTensorProduct_apply]

end HodgeLean.Foundations.Motives
