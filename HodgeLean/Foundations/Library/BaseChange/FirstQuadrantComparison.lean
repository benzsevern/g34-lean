module

public import HodgeLean.Foundations.Library.BaseChange.TotalColumnConeDifferential

@[expose] public section

noncomputable section
open CategoryTheory CochainComplex
namespace HodgeLean.Foundations.Library.BaseChange
universe u

/-- The signed comparison identifies the total column cone with the cone of the total map.
Source: Weibel, An Introduction to Homological Algebra, §§1.5 and 5.6. -/
def totalColumnMappingConeIso
    {R : Type u} [CommRing R]
    (B D : HomologicalComplex₂ (ModuleCat.{u} R)
      (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [B.HasTotal (ComplexShape.up ℤ)] [D.HasTotal (ComplexShape.up ℤ)]
    (φ : B ⟶ D) :
    (columnMappingConeBicomplex φ).total (ComplexShape.up ℤ) ≅
      mappingCone (HomologicalComplex₂.total.map φ (ComplexShape.up ℤ)) :=
  HomologicalComplex.Hom.isoOfComponents (totalColumnConeXIso φ) (by
    intro n m hnm
    have hm : m = n + 1 := hnm.symm
    subst m
    exact totalColumnConeForward_d B D φ n)

/-- A first-quadrant columnwise quasi-isomorphism induces a quasi-isomorphism on totals.
Source: Hartshorne, Algebraic Geometry, III.4.5, double-complex comparison. -/
theorem first_quadrant_totalMap_quasiIso_of_columns
    {R : Type u} [CommRing R]
    (B D : HomologicalComplex₂ (ModuleCat.{u} R)
      (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [B.HasTotal (ComplexShape.up ℤ)] [D.HasTotal (ComplexShape.up ℤ)]
    (φ : B ⟶ D)
    (hB : ∀ a b, a < 0 ∨ b < 0 → Limits.IsZero ((B.X a).X b))
    (hD : ∀ a b, a < 0 ∨ b < 0 → Limits.IsZero ((D.X a).X b))
    (hφ : ∀ a, QuasiIso (φ.f a)) :
    QuasiIso (HomologicalComplex₂.total.map φ (ComplexShape.up ℤ)) := by
  apply (mappingCone_exact_iff_quasiIso _).mp
  intro n
  exact (exactAt_iff_of_quasiIsoAt
    (totalColumnMappingConeIso B D φ).hom n).mp
      (columnMappingCone_total_exact B D φ hB hD hφ n)

#print axioms totalColumnMappingConeIso
#print axioms first_quadrant_totalMap_quasiIso_of_columns
end HodgeLean.Foundations.Library.BaseChange
