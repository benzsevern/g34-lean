module

public import HodgeLean.Foundations.Library.BaseChange.TotalColumnLifting
public import HodgeLean.Foundations.Library.BaseChange.TotalColumnBounds
public import HodgeLean.Foundations.Library.BaseChange.FiniteFiltrationLifting

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Library.BaseChange
universe u

/-- Exact columns imply exactness of a total complex bounded below in both
directions. The vertical lower bound may be minus one, as for a column cone.
Source: Weibel, An Introduction to Homological Algebra, §5.6, acyclic assembly lemma. -/
theorem bounded_below_total_exact_of_columns
    {R : Type u} [CommRing R]
    (B : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [B.HasTotal (ComplexShape.up ℤ)] (lower : ℤ)
    (hB : ∀ a b, a < 0 ∨ b < lower → Limits.IsZero ((B.X a).X b))
    (hcols : ∀ a b, (B.X a).ExactAt b) (n : ℤ) :
    (B.total (ComplexShape.up ℤ)).ExactAt n := by
  rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)]
  apply shortComplex_exact_of_finite_filtration _ (totalColumnFiltration B n)
    ((n - lower).toNat + 1)
  · exact totalColumnFiltration_zero_eq_top_of_horizontalBound B
      (fun a b ha => hB a b (Or.inl ha)) n
  · exact totalColumnFiltration_eq_bot_of_lowerBound B lower hB n _ (by omega)
  · intro p _ z hz hc
    exact totalColumnFiltration_boundary_step B hcols n p z hz hc

/-- The first-quadrant case of the general bounded-below acyclic assembly lemma.
Source: Weibel, An Introduction to Homological Algebra, §5.6, acyclic assembly lemma. -/
theorem first_quadrant_total_exact_of_columns
    {R : Type u} [CommRing R]
    (B : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [B.HasTotal (ComplexShape.up ℤ)]
    (hB : ∀ a b, a < 0 ∨ b < 0 → Limits.IsZero ((B.X a).X b))
    (hcols : ∀ a b, (B.X a).ExactAt b) (n : ℤ) :
    (B.total (ComplexShape.up ℤ)).ExactAt n :=
  bounded_below_total_exact_of_columns B 0 hB hcols n

#print axioms bounded_below_total_exact_of_columns
#print axioms first_quadrant_total_exact_of_columns
end HodgeLean.Foundations.Library.BaseChange
