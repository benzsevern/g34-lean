module

public import HodgeLean.Foundations.Motives.CorrespondenceProductTraceSupportVanishing
public import HodgeLean.Foundations.Motives.CorrespondenceSingularProductTraceDegree

@[expose] public section

/-! # Actual supported product trace vanishing with specified total degree
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original support-codimension vanishing survives the specified actual
total-degree transport.
Source: Fulton, Intersection Theory, §19.1; Hatcher, Algebraic Topology, §3.1. -/
theorem singularProductTraceDegree_cycleSupport_zero (X : TopCat.{0})
    (hX : ∀ i : ℕ, Module.Finite ℚ (Cohomology ℚ X i))
    (Y : Over (Spec (CommRingCat.of ℂ))) [Smooth Y.hom]
    [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (d k n : ℕ) (hd : d + k = n) (τ : Cohomology ℚ X d →ₗ[ℚ] ℚ)
    (γ : AlgebraicCycle Y.left ℚ) (c : ℕ)
    (hc : ∀ ξ ∈ γ.support, (c : ℕ∞) ≤ Order.coheight ξ) (hk : k < 2 * c)
    (T : Set (X × a3b4_an Y.hom))
    (hT : ∀ x ∈ T, x.2 ∈ a3b4_cycleSupport Y.hom γ)
    (β : RelativeCohomology ℚ
      (TopPair.ofSubset (X := TopCat.of (X × a3b4_an Y.hom)) Tᶜ) n) :
    singularProductTraceDegree X (a3b4_an Y.hom) hX d k n hd τ
      (relativeCohomologyToAbsolute ℚ
        (TopPair.ofSubset (X := TopCat.of (X × a3b4_an Y.hom)) Tᶜ) n β) = 0 := by
  subst n
  exact singularProductTrace_cycleSupport_zero X hX Y d k c τ γ hc hk T hT β

end HodgeLean.Foundations.Motives
