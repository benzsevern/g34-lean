module

public import HodgeLean.RealDefs.Filtration

@[expose] public section

/-! # Rational Hodge membership from a single filtration condition
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- Rational classes are fixed by conjugation, so their Hodge membership requires only the ordinary filtration condition. -/
theorem rationalHodgeClass_iff_deRhamFiltration (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] (p : ℕ) (a : H^(2 * p)(X; ℚ)) :
    a ∈ Hdg^p(X; ℚ) ↔
      fieldToDeRhamCohomology ℚ X (2 * p) a ∈
        hodgeFiltrationComplexSubmodule X (p : ℤ) ((2 * p : ℕ) : ℤ) := by
  change (fieldToDeRhamCohomology ℚ X (2 * p) a ∈
      hodgeFiltrationComplexSubmodule X (p : ℤ) ((2 * p : ℕ) : ℤ) ∧
    deRhamConj X ((2 * p : ℕ) : ℤ) (fieldToDeRhamCohomology ℚ X (2 * p) a) ∈
      hodgeFiltrationComplexSubmodule X (p : ℤ) ((2 * p : ℕ) : ℤ)) ↔ _
  rw [deRhamConj_fieldToDeRhamCohomology]
  exact ⟨And.left, fun h => ⟨h, h⟩⟩

end HodgeLean.Foundations.Motives
