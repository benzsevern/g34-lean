module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseCentredChartProofs

/-!
Implication from the radial-push continuity, bijectivity, and branch-tracking lemmas.
Positive radius and separation give a product chart of the moving punctured sphere.
-/

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseCentredChart

open MarkedFullBaseChart (position)

/-- Radial transport identifies the centred window with a product of the parameter window
and the punctured sphere at its centre.
Source: `b65x_lift_continuous`, `b65x_pushList_bijective`, and `b65x_round_centre`. -/
theorem centredChart_isHomeomorph (c : boundary_punctured 17) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j)) :
    IsHomeomorph (centredChart c hR hsep) :=
  centredChart_isHomeomorph_aux c hR hsep

example (c : boundary_punctured 17) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j)) :
    IsHomeomorph (centredChart c hR hsep) :=
  centredChart_isHomeomorph c hR hsep

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseCentredChart
