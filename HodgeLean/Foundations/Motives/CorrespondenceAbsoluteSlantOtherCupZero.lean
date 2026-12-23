module

public import HodgeLean.Foundations.Motives.CorrespondenceAbsoluteCrossOtherCupZero
public import HodgeLean.Foundations.Motives.CorrespondenceAbsoluteSlantZero

@[expose] public section

/-! # Actual absolute slant annihilates original projection cups in other degrees
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular AlgebraicTopology.Simplicial
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Actual absolute slant annihilates original ordered projection cups outside
the selected first-factor degree, retaining the specified total-degree equality.
Source: Hatcher, Algebraic Topology, §3.2, slant products. -/
theorem absoluteSlantZero_projection_cup_other (X Y : TopCat.{0}) (p : ℕ)
    (hd : Even (p + 1)) (c : (rationalChains X).X (p + 1))
    (hc : ((rationalChains X).d (p + 1) p).hom c = 0)
    (r s : ℕ) (h : r + s = (p + 1) + 0) (hr : r ≠ (p + 1))
    (a : Cohomology ℚ X r) (b : Cohomology ℚ Y s) :
    absoluteSlantZero X Y p hd c hc
      (cup (TopCat.of (X × Y)) h
        (cohomologyMap ℚ r (productFirst X Y) a)
        (cohomologyMap ℚ s (productSecond X Y) b)) = 0 := by
  obtain ⟨φ, rfl⟩ := cohomologyClass_surjective (R := ℚ) X r a
  obtain ⟨ψ, rfl⟩ := cohomologyClass_surjective (R := ℚ) Y s b
  apply (cohomologyEquivDualHomology ℚ Y 0).injective
  ext w
  obtain ⟨v, rfl⟩ := ((rationalChains Y).sc 0).moduleCatHomologyClass_surjective w
  rw [absoluteSlantZero_evaluation,
    absoluteCrossHomologyZero_projection_cup_other X Y p hd c hc r s h hr φ ψ v]
  simp only [map_zero, LinearMap.zero_apply]

end HodgeLean.Foundations.Motives
