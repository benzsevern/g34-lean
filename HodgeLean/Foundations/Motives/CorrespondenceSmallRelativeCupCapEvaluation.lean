module

public import HodgeLean.Foundations.Motives.CorrespondenceSmallRelativeCap
public import HodgeLean.Adapters.CycleClassDivisorProduct3Defs

@[expose] public section

/-! # Exact supported cup-cap evaluation on the original chain quotient
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology.Singular AlgebraicTopology.Simplicial
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- On every original small-relative chain, the retained supported cup
functional is the original right cochain evaluated on actual relative cap.
Source: Hatcher, Algebraic Topology, §3.3, cup-cap evaluation. -/
theorem small_relative_cup_cap_evaluation (X : TopCat.{0}) (S T : Set X) (p q : ℕ)
    (u : RelativeCochain ℚ (TopPair.ofSubset (X := X) Sᶜ) p)
    (v : RelativeCochain ℚ (TopPair.ofSubset (X := X) Tᶜ) q)
    (c : (ccm14_smallRelativeComplex X S T).X (p + q)) :
    ccm14_smallRelativeCup X S T p q u v c = v (smallRelativeCap X S T p q u c) := by
  letI : Epi ((ccm14_smallProjection X S T).f (p + q)) :=
    epi_of_isColimit_cofork (ccm14_projectionIsCokernel X S T (p + q))
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((ccm14_smallProjection X S T).f (p + q))).mp inferInstance c
  have h := LinearMap.congr_fun (ccm15_smallCup_projection X S T p q u v) z
  rw [smallRelativeCap_projection]
  exact h.trans (supported_cup_cap_lift_evaluation X S T p q u v z)

#print axioms small_relative_cup_cap_evaluation
end HodgeLean.Foundations.Motives
