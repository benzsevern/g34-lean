module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.HolomorphicUnitLocalLog
public import HodgeLean.Foundations.LefschetzOneOne.AnalyticDefs
public import Mathlib.Topology.Sheaves.LocallySurjective

@[expose] public section

/-! Local surjectivity of the fixed normalized analytic exponential morphism. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Foundations.Analytic
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Every actual unit section lifts locally through the fixed normalized exponential.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I, Theorem 11.30. -/
theorem exponential_locallySurjective (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :
    CategoryTheory.Presheaf.IsLocallySurjective
      (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) (exponential X).hom := by
  apply (TopCat.Presheaf.isLocallySurjective_iff (exponential X).hom).mpr
  intro U u x hx
  obtain ⟨V, hVU, hxV, f, hf⟩ := holomorphicUnit_local_log (f4_analytification X) U u.toMul ⟨x, hx⟩
  refine ⟨V, hVU, ⟨f, ?_⟩, hxV⟩
  apply Units.ext
  apply Subtype.ext
  funext y
  change Complex.exp ((2 * Real.pi * Complex.I) * f.val y) =
    u.toMul.val.val ⟨y.val, hVU y.property⟩
  exact hf y

#print axioms exponential_locallySurjective
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
