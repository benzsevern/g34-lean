module

public import HodgeLean.Foundations.Motives.CorrespondenceSupportedSingularProductTrace
public import HodgeLean.Adapters.NormalConeB4aClassCyclePurity

@[expose] public section

/-! # Original product trace vanishing below target-support codimension
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A supported product trace vanishes below twice the actual codimension
bound on every original component of the target cycle support.
Source: Fulton, Intersection Theory, §19.1; Hatcher, Algebraic Topology, §3.1. -/
theorem singularProductTrace_cycleSupport_zero (X : TopCat.{0})
    (hX : ∀ i : ℕ, Module.Finite ℚ (Cohomology ℚ X i))
    (Y : Over (Spec (CommRingCat.of ℂ))) [Smooth Y.hom]
    [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (d k c : ℕ) (τ : Cohomology ℚ X d →ₗ[ℚ] ℚ)
    (γ : AlgebraicCycle Y.left ℚ)
    (hc : ∀ ξ ∈ γ.support, (c : ℕ∞) ≤ Order.coheight ξ) (hk : k < 2 * c)
    (T : Set (X × a3b4_an Y.hom))
    (hT : ∀ x ∈ T, x.2 ∈ a3b4_cycleSupport Y.hom γ)
    (β : RelativeCohomology ℚ
      (TopPair.ofSubset (X := TopCat.of (X × a3b4_an Y.hom)) Tᶜ) (d + k)) :
    singularProductTrace X (a3b4_an Y.hom) hX d k τ
      (relativeCohomologyToAbsolute ℚ
        (TopPair.ofSubset (X := TopCat.of (X × a3b4_an Y.hom)) Tᶜ) (d + k) β) = 0 := by
  obtain ⟨α, hα⟩ := singularProductTrace_supported X (a3b4_an Y.hom) hX d k τ
    T (a3b4_cycleSupport Y.hom γ) hT β
  letI := ModuleCat.subsingleton_of_isZero
    (a3b4a_classSupport_vanishing_below_codimension Y.hom γ c hc k hk)
  rw [← hα, Subsingleton.elim α 0, map_zero]

end HodgeLean.Foundations.Motives
