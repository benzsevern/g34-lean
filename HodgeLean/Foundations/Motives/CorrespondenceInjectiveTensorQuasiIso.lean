module

public import HodgeLean.Foundations.Motives.CorrespondenceTensorHomotopyEquivalence
public import HodgeLean.Foundations.Motives.CorrespondenceUpNatTensorSigns
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective

@[expose] public section

noncomputable section
open CategoryTheory HomologicalComplex
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- An additive total tensor product preserves quasi-isomorphisms between complexes
whose terms in both factors are injective. -/
theorem tensorComplexMap_quasiIso_of_injective
    {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
    [Abelian C₁] [Abelian C₂] [Abelian D]
    (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ A, (F.obj A).Additive]
    {K₁ L₁ : CochainComplex C₁ ℕ} {K₂ L₂ : CochainComplex C₂ ℕ}
    [HasMapBifunctor K₁ K₂ F (.up ℕ)] [HasMapBifunctor L₁ L₂ F (.up ℕ)]
    [∀ n, Injective (K₁.X n)] [∀ n, Injective (L₁.X n)]
    [∀ n, Injective (K₂.X n)] [∀ n, Injective (L₂.X n)]
    (f₁ : K₁ ⟶ L₁) (f₂ : K₂ ⟶ L₂) [QuasiIso f₁] [QuasiIso f₂] :
    QuasiIso (mapBifunctorMap f₁ f₂ F (.up ℕ)) := by
  obtain ⟨e₁, he₁⟩ := (CochainComplex.quasiIso_iff_of_injective f₁).mp inferInstance
  obtain ⟨e₂, he₂⟩ := (CochainComplex.quasiIso_iff_of_injective f₂).mp inferInstance
  subst f₁
  subst f₂
  exact (tensorComplexHomotopyEquiv F (.up ℕ) e₁ e₂).quasiIso_hom

end HodgeLean.Foundations.Motives
