module

public import HodgeLean.Foundations.LefschetzOneOne.Sequence

@[expose] public section

/-! # The integral cohomological obstruction

Exactness identifies the obstruction before a Dolbeault comparison or rational denominator step.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs
set_option quotPrecheck false in
local notation "Sheaf.H.map" => CategoryTheory.Sheaf.H.map.{0}

namespace HodgeLean.Foundations.LefschetzOneOne

/-- An integral degree-two class lifts to the analytic Picard group exactly when its
image in the second cohomology of the holomorphic structure sheaf vanishes.
The identification of the latter group with H⁰'² is a separate comparison.
Source: Voisin I, Theorems 11.30–11.31; Mathlib Sheaf.H.longSequence_exact₁. -/
theorem integralChernLift (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (c : H^2(X; ℤ)) :
    (∃ L : analyticPicard X, integralChernClass X L = c) ↔
      Sheaf.H.map (integerInclusion X) 2 c = 0 := by
  constructor
  · rintro ⟨L, rfl⟩
    change Sheaf.H.map (integerInclusion X) 2
      (-(Sheaf.H.δ.{0} (exponentialSequence X).choose_spec 1 2 rfl L)) = 0
    have hz := (Sheaf.H.longSequence_exact.{0} (exponentialSequence X).choose_spec 1 2 rfl).zero 2
    rw [map_neg, neg_eq_zero]
    exact congrArg (fun f ↦ f L) hz
  · intro hc
    obtain ⟨L, hL⟩ := Sheaf.H.longSequence_exact₁.{0} (exponentialSequence X).choose_spec c hc
      (n₀ := 1) rfl
    refine ⟨-L, ?_⟩
    change -(Sheaf.H.δ.{0} (exponentialSequence X).choose_spec 1 2 rfl (-L)) = c
    rw [map_neg, neg_neg, hL]

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] : ∃ L : analyticPicard X, integralChernClass X L = 0 :=
  ⟨0, map_zero _⟩

#print axioms integralChernLift

end HodgeLean.Foundations.LefschetzOneOne
