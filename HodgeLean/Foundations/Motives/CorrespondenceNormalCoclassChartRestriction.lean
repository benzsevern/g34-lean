module

public import HodgeLean.Adapters.NormalConeB4aClassRestriction

@[expose] public section

/-! # Actual normal coclasses after restricting the original chart source
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Restricting the chart source leaves its actual normal-projection coclass
unchanged on every specified smaller neighbourhood.
Source: Bott--Tu, Differential Forms in Algebraic Topology, §6. -/
theorem chartNormalProjectionCoclass_restrOpen
    {M : Type} [TopologicalSpace M] (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℕ)
    (e : OpenPartialHomeomorph M (E × (Fin p → ℂ)))
    (S : Set M) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (U : Set M) (hU : IsOpen U) (W : Set M)
    (hW : W ⊆ (e.restrOpen U hU).source) :
    chartNormalProjectionCoclass E p (e.restrOpen U hU) S (fun y hy => hS y hy.1) W hW =
      chartNormalProjectionCoclass E p e S hS W (fun y hy => (hW hy).1) := by
  have he : chartNormalProjectionPair E p (e.restrOpen U hU) S
        (fun y hy => hS y hy.1) W hW =
      chartNormalProjectionPair E p e S hS W (fun y hy => (hW hy).1) := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext y
      apply Subtype.ext
      rfl
    · ext y
      rfl
  unfold chartNormalProjectionCoclass
  rw [he]

end HodgeLean.Foundations.Motives
