module

public import HodgeLean.Foundations.Algebraic.GrassmannianRepChartRing
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

@[expose] public section

/-! # Grassmannian representability: smoothness

The Plücker charts cover the Grassmannian and are affine spaces of dimension `k(n-k)` over
`Spec ℤ`, so the Grassmannian is smooth of relative dimension `k(n-k)` over `Spec ℤ`.
-/

open CategoryTheory AlgebraicGeometry

namespace HodgeLean.Foundations.Algebraic

/-- The Grassmannian is smooth of relative dimension `k(n-k)` over `Spec ℤ`.
Source: EGA I, §9.7.3; Stacks Project, Tag 089T. -/
theorem f5rep_grassmannian_smooth (k n : ℕ) :
    SmoothOfRelativeDimension (f5_chartDimension k n) (f5_grassmannian k n).hom := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension (f5_chartDimension k n)) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension (f5_chartDimension k n)) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top
    (P := @SmoothOfRelativeDimension (f5_chartDimension k n))
    (fun I => f5_chart k n I) (f5rep_charts_cover k n)]
  intro I
  obtain ⟨e, he⟩ := f5rep_chart_affineSpace I
  rw [← he, MorphismProperty.cancel_left_of_respectsIso
    (P := @SmoothOfRelativeDimension (f5_chartDimension k n))]
  exact AffineSpace.smoothOfRelativeDimension_of_card_eq _ (Nat.card_fin _)

example (n : ℕ) : Smooth (f5_grassmannian 1 n).hom :=
  (f5rep_grassmannian_smooth 1 n).smooth

end HodgeLean.Foundations.Algebraic
