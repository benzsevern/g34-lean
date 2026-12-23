module

public import HodgeLean.Foundations.Library.BaseChange.FirstQuadrantComparison
public import HodgeLean.Foundations.Library.BaseChange.DoubleCechFirstQuadrant

@[expose] public section

noncomputable section
open CategoryTheory
namespace AlgebraicGeometry.Scheme.Modules
universe u

/-- The original double Čech augmentation induces a quasi-isomorphism on total complexes.
Source: Hartshorne, Algebraic Geometry, III.4.5. -/
theorem doubleCechAugmentation_total_quasiIso
    {A : Type u} [CommRing A] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of A)) [IsSeparated g]
    (M : Y.Modules) [M.IsQuasicoherent]
    (K L : Y.OrderedAffineCover)
    [(orderedCechRowBicomplex g M K).HasTotal (ComplexShape.up ℤ)]
    [(doubleCechBicomplex g M K L).HasTotal (ComplexShape.up ℤ)] :
    QuasiIso (HomologicalComplex₂.total.map
      (doubleCechAugmentation g M K L) (ComplexShape.up ℤ)) :=
  HodgeLean.Foundations.Library.BaseChange.first_quadrant_totalMap_quasiIso_of_columns
    _ _ (doubleCechAugmentation g M K L)
    (orderedCechRowBicomplex_firstQuadrant g M K)
    (doubleCechBicomplex_firstQuadrant g M K L)
    (doubleCechAugmentation_column_quasiIso g M K L)

#print axioms doubleCechAugmentation_total_quasiIso
end AlgebraicGeometry.Scheme.Modules
