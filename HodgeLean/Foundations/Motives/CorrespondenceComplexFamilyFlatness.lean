module

public import HodgeLean.Foundations.Motives.CorrespondenceComplexDominantChains

@[expose] public section

/-! # Flat complex parameters on integral chain components
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeLean.Adapters HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- A chain component with generic complex parameter is flat over that line. -/
theorem complex_dominant_component_flat
    (X : Over (Spec ↧ℂ)) [IsProper X.hom] (y : (a3n_T X).left)
    (hy : a3n_p X y = genericPoint (a3m_Pn 1)) :
    Flat (cycleComponentι (a3n_T X).left y ≫ a3n_p X) := by
  letI : IsProper (a3n_p X) :=
    inferInstanceAs (IsProper (pullback.snd X.hom a3n_P1.hom))
  apply projective_line_flat_of_genericPoint
    (cycleComponent (a3n_T X).left y) (cycleComponentι (a3n_T X).left y ≫ a3n_p X)
  rw [Scheme.Hom.comp_apply, a3m_cycleComponentι_genericPoint]
  exact hy

/-- Principal divisors are boundaries of chains with actual flat complex
parameter maps on every nonzero integral component. -/
theorem principal_mem_flat_complex_boundary
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (w : X.left) (φ : (cycleComponent X.left w).functionField) (hφ : φ ≠ 0) :
    ∃ Z : AlgebraicCycle (a3n_T X).left ℚ,
      (∀ y, Z y ≠ 0 → Flat (cycleComponentι (a3n_T X).left y ≫ a3n_p X)) ∧
      a3k_bd X Z = a2_principalCycle X.left ℚ w φ := by
  obtain ⟨Z, hdom, hZ⟩ := principal_mem_complex_dominant_boundary X w φ hφ
  exact ⟨Z, fun y hy => complex_dominant_component_flat X y (hdom y hy), hZ⟩

end HodgeLean.Foundations.Motives
