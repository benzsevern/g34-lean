module

public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
public import Mathlib.Algebra.Category.ModuleCat.Abelian

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Library.BaseChange
universe u

/-- A morphism of module complexes is a quasi-isomorphism exactly when its
actual Mathlib mapping cone is exact in every degree.
Source: Weibel, An Introduction to Homological Algebra, §1.5, mapping-cone criterion. -/
theorem mappingCone_exact_iff_quasiIso
    {R : Type u} [CommRing R] {B D : CochainComplex (ModuleCat.{u} R) ℤ}
    (φ : B ⟶ D) :
    (∀ n : ℤ, (CochainComplex.mappingCone φ).ExactAt n) ↔ QuasiIso φ := by
  let C := ModuleCat.{u} R
  rw [← HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_exactAt]
  have h := (HomotopyCategory.subcategoryAcyclic C).trW_iff_of_distinguished
    (CochainComplex.mappingCone.triangleh φ)
    (HomotopyCategory.mappingCone_triangleh_distinguished φ)
  change (HomotopyCategory.subcategoryAcyclic C).trW
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map φ) ↔
    HomotopyCategory.subcategoryAcyclic C
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj (CochainComplex.mappingCone φ)) at h
  apply h.symm.trans
  rw [← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic,
    HomotopyCategory.quotient_map_mem_quasiIso_iff,
    HomologicalComplex.mem_quasiIso_iff]

#print axioms mappingCone_exact_iff_quasiIso
end HodgeLean.Foundations.Library.BaseChange
