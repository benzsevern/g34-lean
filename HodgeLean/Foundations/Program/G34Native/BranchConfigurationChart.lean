module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.BranchConfigurationChartProofs

/-! Implication from collision-free affine branch motion to preservation of positive
peripheral classes by the punctured-sphere chart. -/

@[expose] public section

open Set Topology

namespace HodgeLean.Foundations.Program.G34Native

/-- The fibre move sends a positive peripheral lasso to the exact based class
of a positive lasso at the same moving puncture.
Source: The affine-track transport in `MarkedPlumbingPositiveChartProofs`,
using Hatcher, Algebraic Topology, §1.3. -/
theorem branch_chart_preserves_affine_track {B : Type*} [TopologicalSpace B] {r : ℕ}
    {D : B → Fin r → OnePoint ℂ} {b₀ t : B}
    (T : BranchConfigurationChart D b₀) (p : Path b₀ t)
    (a : unitInterval → Fin r → ℂ) (ha : Continuous a)
    (hi : ∀ u, Function.Injective (a u))
    (hbranch : ∀ u j, (a u j : OnePoint ℂ) = D (p u) j)
    (y : ↥(Set.range (D b₀))ᶜ) (j : Fin r)
    (L : PeripheralLasso (Set.range (D b₀)) y (D b₀ j)) :
    ∃ M : PeripheralLasso (Set.range (D t)) (T.move t y) (D t j),
      FundamentalGroup.fromPath ⟦M.loop⟧ =
        FundamentalGroup.map ⟨T.move t, (T.move t).continuous⟩ y
          (FundamentalGroup.fromPath ⟦L.loop⟧) :=
  branch_chart_preserves_affine_track_aux T p a ha hi hbranch y j L

example {B : Type*} [TopologicalSpace B] {r : ℕ}
    {D : B → Fin r → OnePoint ℂ} {b₀ t : B}
    (T : BranchConfigurationChart D b₀) (p : Path b₀ t)
    (a : unitInterval → Fin r → ℂ) (ha : Continuous a)
    (hi : ∀ u, Function.Injective (a u))
    (hbranch : ∀ u j, (a u j : OnePoint ℂ) = D (p u) j)
    (y : ↥(Set.range (D b₀))ᶜ) (j : Fin r)
    (L : PeripheralLasso (Set.range (D b₀)) y (D b₀ j)) :
    ∃ M : PeripheralLasso (Set.range (D t)) (T.move t y) (D t j),
      FundamentalGroup.fromPath ⟦M.loop⟧ =
        FundamentalGroup.map ⟨T.move t, (T.move t).continuous⟩ y
          (FundamentalGroup.fromPath ⟦L.loop⟧) :=
  branch_chart_preserves_affine_track T p a ha hi hbranch y j L

/-- With all scales equal to one, the ordered branch positions are their affine labels.
Source: The reference equality in `marked_plumbing_slit_indices_aux`,
using G34 v1.5, Appendix A. -/
theorem marked_plumbing_base_branches_reference (e : Fin 17 → ℕ) :
    markedPlumbingBaseBranches e (markedPlumbingBaseReference e) =
      fun j ↦ ((j.val : ℂ) : OnePoint ℂ) := by
  have hpower : (fun j ↦ (1 : Fin 17 → ℂ) j ^ e j) = 1 := by
    funext j
    exact one_pow (e j)
  change marked_plumbing_branches (fun j ↦ (1 : Fin 17 → ℂ) j ^ e j) = _
  rw [hpower]
  exact funext fun j ↦ congrArg (fun z : ℂ ↦ (z : OnePoint ℂ))
    (MarkedPlumbingAtlasDefs.plumbingPosition_one j.val (MarkedPlumbingAtlasDefs.plumbingChain j))

example (e : Fin 17 → ℕ) (j : Fin 20) :
    markedPlumbingBaseBranches e (markedPlumbingBaseReference e) j =
      ((j.val : ℂ) : OnePoint ℂ) :=
  congrFun (marked_plumbing_base_branches_reference e) j

end HodgeLean.Foundations.Program.G34Native
