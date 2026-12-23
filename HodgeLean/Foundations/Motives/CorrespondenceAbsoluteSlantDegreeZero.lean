module

public import HodgeLean.Foundations.Motives.CorrespondenceAbsoluteSlantCupZero
public import HodgeLean.Foundations.Motives.CorrespondenceAbsoluteSlantOtherCupZero

@[expose] public section

/-! # Original absolute degree-zero slant with a positive degree index
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular AlgebraicTopology.Simplicial
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- Actual absolute slant in output degree zero, indexed by its original
positive first-factor degree.
Source: Hatcher, Algebraic Topology, §3.2, slant products. -/
def absoluteSlantDegreeZero (X Y : TopCat.{0}) (d : ℕ)
    (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0) :
    Cohomology ℚ (TopCat.of (X × Y)) (d + 0) →ₗ[ℚ] Cohomology ℚ Y 0 := by
  cases d with
  | zero => omega
  | succ p => exact absoluteSlantZero X Y p hd c (by simpa using hc)

/-- The positive degree index retains the original selected projection-cup formula.
Source: Hatcher, Algebraic Topology, §3.2, slant products. -/
theorem absoluteSlantDegreeZero_projection_cup (X Y : TopCat.{0}) (d : ℕ)
    (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0)
    (φ : Cocycle ℚ (TopCat.toSSet.obj X) d)
    (ψ : Cocycle ℚ (TopCat.toSSet.obj Y) 0) :
    absoluteSlantDegreeZero X Y d hd hpos c hc
      (cup (TopCat.of (X × Y)) rfl
        (cohomologyMap ℚ d (productFirst X Y) (cohomologyClass X d φ))
        (cohomologyMap ℚ 0 (productSecond X Y) (cohomologyClass Y 0 ψ))) =
      φ.1 c • cohomologyClass Y 0 ψ := by
  cases d with
  | zero => omega
  | succ p => exact absoluteSlantZero_projection_cup X Y p hd c (by simpa using hc) φ ψ

/-- The positive degree index retains vanishing on every other first-factor degree.
Source: Hatcher, Algebraic Topology, §3.2, slant products. -/
theorem absoluteSlantDegreeZero_projection_cup_other (X Y : TopCat.{0}) (d : ℕ)
    (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0)
    (r s : ℕ) (h : r + s = d + 0) (hr : r ≠ d)
    (a : Cohomology ℚ X r) (b : Cohomology ℚ Y s) :
    absoluteSlantDegreeZero X Y d hd hpos c hc
      (cup (TopCat.of (X × Y)) h
        (cohomologyMap ℚ r (productFirst X Y) a)
        (cohomologyMap ℚ s (productSecond X Y) b)) = 0 := by
  cases d with
  | zero => omega
  | succ p =>
    exact absoluteSlantZero_projection_cup_other X Y p hd c
      (by simpa using hc) r s h hr a b

end HodgeLean.Foundations.Motives
