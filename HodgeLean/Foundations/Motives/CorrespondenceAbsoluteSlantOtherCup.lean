module

public import HodgeLean.Foundations.Motives.CorrespondenceAbsoluteCrossOtherCup
public import HodgeLean.Foundations.Motives.CorrespondenceAbsoluteSlantCohomology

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
theorem absoluteSlantPositive_projection_cup_other (X Y : TopCat.{0}) (d q : ℕ)
    (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0)
    (r s : ℕ) (h : r + s = d + (q + 1)) (hr : r ≠ d)
    (a : Cohomology ℚ X r) (b : Cohomology ℚ Y s) :
    absoluteSlantPositive X Y d q hd hpos c hc
      (cup (TopCat.of (X × Y)) h
        (cohomologyMap ℚ r (productFirst X Y) a)
        (cohomologyMap ℚ s (productSecond X Y) b)) = 0 := by
  obtain ⟨φ, rfl⟩ := cohomologyClass_surjective (R := ℚ) X r a
  obtain ⟨ψ, rfl⟩ := cohomologyClass_surjective (R := ℚ) Y s b
  apply (cohomologyEquivDualHomology ℚ Y (q + 1)).injective
  ext w
  obtain ⟨v, rfl⟩ := ((rationalChains Y).sc (q + 1)).moduleCatHomologyClass_surjective w
  rw [absoluteSlantPositive_evaluation,
    absoluteCrossHomologyPositive_projection_cup_other X Y d q hd hpos c hc r s h hr φ ψ v]
  simp only [map_zero, LinearMap.zero_apply]

end HodgeLean.Foundations.Motives
