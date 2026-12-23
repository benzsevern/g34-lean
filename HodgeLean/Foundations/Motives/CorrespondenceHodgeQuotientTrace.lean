module

public import HodgeLean.Foundations.Motives.CorrespondenceQuotientTraceMap
public import HodgeLean.Foundations.Motives.CorrespondenceComplexTraceDuality
public import HodgeLean.Foundations.Motives.CorrespondenceComplexifiedCupFiltrationVanishing

@[expose] public section

/-! # Trace on the actual Hodge filtration quotient
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual complex trace induces a linear map from the first filtration
quotient to the full dual of the complementary filtration subspace. -/
def hodgeQuotientTrace (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n i j p : ℕ) (hX : TopologicalSpace.dim X.left = n)
    (hij : i + j = 2 * n) (hp : p ≤ n + 1) :
    ((ℂ ⊗[ℚ] HQ X i) ⧸
      (hodgeFiltrationComplexSubmodule X (p : ℤ) (i : ℤ)).comap (bettiDeRhamHQ X i)) →ₗ[ℂ]
      Module.Dual ℂ ((hodgeFiltrationComplexSubmodule X
        ((n + 1 - p : ℕ) : ℤ) (j : ℤ)).comap (bettiDeRhamHQ X j)) :=
  quotientTraceMap (Classical.choose (exists_complex_trace_duality X n i j hX hij)) _ _
    (by
      intro x hx y hy
      rw [Classical.choose_spec (exists_complex_trace_duality X n i j hX hij)]
      rw [complexifiedCup_eq_zero_of_deRhamFiltration X p (n + 1 - p)
        i j (2 * n) hij x y hx hy (by omega), map_zero])

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n i j p : ℕ) (hX : TopologicalSpace.dim X.left = n)
    (hij : i + j = 2 * n) (hp : p ≤ n + 1) :
    hodgeQuotientTrace X n i j p hX hij hp 0 = 0 := map_zero _

/-- The quotient trace retains exactly the original ordered cup and trace. -/
theorem hodgeQuotientTrace_mkQ (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n i j p : ℕ) (hX : TopologicalSpace.dim X.left = n)
    (hij : i + j = 2 * n) (hp : p ≤ n + 1)
    (x : ℂ ⊗[ℚ] HQ X i)
    (y : ((hodgeFiltrationComplexSubmodule X ((n + 1 - p : ℕ) : ℤ) (j : ℤ)).comap
      (bettiDeRhamHQ X j))) :
    hodgeQuotientTrace X n i j p hX hij hp
      (((hodgeFiltrationComplexSubmodule X (p : ℤ) (i : ℤ)).comap
        (bettiDeRhamHQ X i)).mkQ x) y =
      complexifiedTrace X n ((cupProductOf X).cupC hij x y) := by
  change (Classical.choose (exists_complex_trace_duality X n i j hX hij)) x y = _
  exact Classical.choose_spec (exists_complex_trace_duality X n i j hX hij) x y

/-- Every functional on the actual complementary filtration is represented by
a class in the actual filtration quotient. -/
theorem hodgeQuotientTrace_surjective (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n i j p : ℕ) (hX : TopologicalSpace.dim X.left = n)
    (hij : i + j = 2 * n) (hp : p ≤ n + 1) :
    Function.Surjective (hodgeQuotientTrace X n i j p hX hij hp) :=
  quotientTraceMap_surjective _ _ _ _

/-- Injectivity of the actual filtration quotient trace is equivalent to the
reverse dimension inequality in the original complementary degrees. -/
theorem hodgeQuotientTrace_injective_iff_dimension_ge (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n i j p : ℕ) (hX : TopologicalSpace.dim X.left = n)
    (hij : i + j = 2 * n) (hp : p ≤ n + 1) :
    Function.Injective (hodgeQuotientTrace X n i j p hX hij hp) ↔
      Module.finrank ℂ (ℂ ⊗[ℚ] HQ X j) ≤
        Module.finrank ℂ ((hodgeFiltrationComplexSubmodule X (p : ℤ) (i : ℤ)).comap
          (bettiDeRhamHQ X i)) +
        Module.finrank ℂ ((hodgeFiltrationComplexSubmodule X
          ((n + 1 - p : ℕ) : ℤ) (j : ℤ)).comap (bettiDeRhamHQ X j)) := by
  letI : FiniteDimensional ℚ (HQ X i) := (finbetti_finiteBetti X).finite i
  letI : FiniteDimensional ℚ (HQ X j) := (finbetti_finiteBetti X).finite j
  exact quotientTraceMap_injective_iff_dimension_ge _ _ _ _

#print axioms hodgeQuotientTrace_injective_iff_dimension_ge
#print axioms hodgeQuotientTrace_surjective
#print axioms hodgeQuotientTrace_mkQ
end HodgeLean.Foundations.Motives
