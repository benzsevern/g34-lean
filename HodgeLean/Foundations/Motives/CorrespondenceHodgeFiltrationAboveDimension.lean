module

public import HodgeLean.Foundations.Motives.CorrespondenceHodgeCutoffAboveDimension

@[expose] public section

/-! # Vanishing of the literal Hodge filtration above the complex dimension
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The literal Hodge filtration is zero above the complex dimension in every cohomological degree. -/
theorem hodgeFiltration_eq_bot_above_dimension (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] (p n : ℤ) (hp : (TopologicalSpace.dim X.left : ℤ) < p) :
    hodgeFiltrationComplexSubmodule X p n = ⊥ := by
  have hz := hodgeFilteredDeRhamComplex_isZero_above_dimension X p hp
  letI : (hodgeFilteredDeRhamComplex X p).IsStrictlyGE (n + 1) :=
    ⟨fun i _ => (HomologicalComplex.eval (AnalyticAdditiveSheaf X) (.up ℤ) i).map_isZero hz⟩
  letI := HodgeLean.RealDefs.hypercohomology_subsingleton_of_isStrictlyGE X
    (hodgeFilteredDeRhamComplex X p) (by omega : n < n + 1)
  apply eq_bot_iff.mpr
  rintro _ ⟨β, rfl⟩
  rw [Subsingleton.elim β 0, map_zero]
  exact Submodule.zero_mem _

end HodgeLean.Foundations.Motives
