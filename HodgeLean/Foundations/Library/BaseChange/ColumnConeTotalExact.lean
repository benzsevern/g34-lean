module

public import HodgeLean.Foundations.Library.BaseChange.ColumnMappingCone
public import HodgeLean.Foundations.Library.BaseChange.AcyclicTotal

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Library.BaseChange
universe u

/-- The actual total of column mapping cones is exact for a first-quadrant
columnwise quasi-isomorphism. This applies the general acyclic assembly
lemma at vertical lower bound minus one.
Source: Weibel, An Introduction to Homological Algebra, §§1.5 and 5.6. -/
theorem columnMappingCone_total_exact
    {R : Type u} [CommRing R]
    (B D : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    (φ : B ⟶ D)
    (hB : ∀ a b, a < 0 ∨ b < 0 → Limits.IsZero ((B.X a).X b))
    (hD : ∀ a b, a < 0 ∨ b < 0 → Limits.IsZero ((D.X a).X b))
    (hφ : ∀ a, QuasiIso (φ.f a)) (n : ℤ) :
    ((columnMappingConeBicomplex φ).total (ComplexShape.up ℤ)).ExactAt n :=
  bounded_below_total_exact_of_columns (columnMappingConeBicomplex φ) (-1)
    (columnMappingConeBicomplex_lowerBound φ hB hD)
    (columnMappingConeBicomplex_exact φ hφ) n

#print axioms columnMappingCone_total_exact
end HodgeLean.Foundations.Library.BaseChange
