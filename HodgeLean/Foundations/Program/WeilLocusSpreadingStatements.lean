module

public import HodgeLean.Foundations.Program.WeilLocusSpreadingProofs

@[expose] public section

open scoped ContDiff Manifold
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint Set
open HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Papers HodgeLean.Adapters
open HodgeLean.Foundations.WeilPower HodgeLean.Foundations.Symplectic

namespace HodgeLean.Foundations.Program

/-! # Weil-locus spreading adapter

Implication from cycle parametrization, rational cohomology transport and a fixed Weil space
 to a countable union of closed analytic subsets. The geometric inputs are not constructed.
-/

/-- The algebraic Weil locus from the explicit geometric inputs.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry II, §3.3.2;
G34 v1.5, Lemma 6.1; composition of `f1_spread_of_parametrization` and
`f1_weilAlgLocus_eq`. -/
theorem weilAlgLocusSpreading :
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
      {m | g32t_WeilAlg (univ m)} = ⋃₀ C :=
  weilAlgLocusSpreading_aux

/-- The exact spread argument of `g34a_remainingFields` and field of `g34q_premises`. -/
example (F : wtr_UniversalFamily 4 1) {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (φ : ∀ m, HQ (F.univ m).X (2 * f1_weilDegree (F.univ m)) ≃ₗ[ℚ] V) (W : Submodule ℚ V)
    (hφW : ∀ m (hW : letI := (torusCohomology_cupProductOf (F.univ m).X).finite
        (F.univ m).W.IsWeilType),
      (weilClassOf (finiteBetti_abelian (F.univ m).X)
        (spec_bettiDeRhamIso_abelian (F.univ m).X) (hodgeDecomposition_of_abelian (F.univ m).X)
        (torusCohomology_cupProductOf (F.univ m).X) (F.univ m).W hW).map
          (φ m).toLinearMap = W)
    (H : f1_CycleParametrization (Fin (4 ^ 2) → ℂ) (wtr_Domain 4)
      (f1_fibreClasses F.univ φ)) :
    ∃ C : Set (Set (wtr_Domain 4)), C.Countable ∧
      (∀ Z ∈ C, IsClosedAnalytic (Fin (4 ^ 2) → ℂ) Z) ∧
      {m | wtr_WeilAlg (F.univ m)} = ⋃₀ C :=
  weilAlgLocusSpreading F.univ φ W hφW
    (fun m ↦ (F.member m).polarized.isWeilType) H

/-- Zero effective classes cannot span a nonzero rational Weil-space model. -/
example : ¬ (⊤ : Submodule ℚ ℚ) ≤ Submodule.span ℚ ({0} : Set ℚ) := by
  simp

end HodgeLean.Foundations.Program
