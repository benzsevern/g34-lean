module

public import HodgeLean.Foundations.Program.CycleSpreadingDefs
import HodgeLean.Foundations.Program.CycleSpreading

@[expose] public section

open scoped ContDiff Manifold
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint Set
open HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Papers HodgeLean.Adapters
open HodgeLean.Foundations.WeilPower HodgeLean.Foundations.Symplectic

namespace HodgeLean.Foundations.Program

/-! # Weil-locus spreading: auxiliary target

Implication from cycle parametrization and a fixed Weil-space marking.
-/

theorem weilAlgLocusSpreading_aux :
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ω M]
    (univ : M → g32t_Sixfold) {V : Type} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V]
    (φ : ∀ m, HQ (univ m).X (2 * f1_weilDegree (univ m)) ≃ₗ[ℚ] V)
    (W : Submodule ℚ V),
    (∀ m (hW : letI := (torusCohomology_cupProductOf (univ m).X).finite
        (univ m).W.IsWeilType),
      (weilClassOf (finiteBetti_abelian (univ m).X)
        (spec_bettiDeRhamIso_abelian (univ m).X)
        (hodgeDecomposition_of_abelian (univ m).X)
        (torusCohomology_cupProductOf (univ m).X) (univ m).W hW).map
          (φ m).toLinearMap = W) →
    (∀ m, letI := (torusCohomology_cupProductOf (univ m).X).finite
      (univ m).W.IsWeilType) →
    f1_CycleParametrization E M (f1_fibreClasses univ φ) →
    ∃ C : Set (Set M), C.Countable ∧ (∀ Z ∈ C, IsClosedAnalytic E Z) ∧
      {m | g32t_WeilAlg (univ m)} = ⋃₀ C := by
  intro E _ _ _ M _ _ _ _ univ V _ _ _ φ W hφW hWeil H
  obtain ⟨C, hC, hAnalytic, hLocus⟩ := f1_spread_of_parametrization H W
  exact ⟨C, hC, hAnalytic, (f1_weilAlgLocus_eq univ φ W hφW hWeil).trans hLocus⟩

#print axioms weilAlgLocusSpreading_aux

end HodgeLean.Foundations.Program
