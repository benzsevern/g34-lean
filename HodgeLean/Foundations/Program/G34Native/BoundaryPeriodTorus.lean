module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorusProofs

/-! The comparison of the projection fibre with the actual algebraic complex points.
The relative projective presentation and cycle incidence belong to later units. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry HodgeLean.Papers
open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus

local notation "PeriodBase" => wtr_Domain 4

/-- Inverse theta identifies the algebraic fibre with the entire fibre of the analytic projection.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., Theorem 4.5.1;
Griffiths, Publ. Math. IHES 38 (1970), §7(c). -/
theorem fibrePoint_isHomeomorph (τ : PeriodBase) : IsHomeomorph (fibrePoint τ) :=
  fibrePoint_isHomeomorph_aux τ

/-- The named fibre comparison for the relative projective presentation.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., Theorem 4.5.1. -/
def fibreHomeomorph (τ : PeriodBase) :
    ComplexPoint (boundary_g34_universalFamily.univ τ).X ≃ₜ
      {y : TotalSpace // projection y = τ} :=
  IsHomeomorph.homeomorph (fibrePoint τ) (fibrePoint_isHomeomorph τ)

example (τ : PeriodBase) (x : ComplexPoint (boundary_g34_universalFamily.univ τ).X) :
    fibreHomeomorph τ x = fibrePoint τ x := rfl

end HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus
