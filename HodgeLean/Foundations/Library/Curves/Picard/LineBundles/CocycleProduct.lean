module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.MatchingDual

@[expose] public section

/-! # Products of transition data

The common refinement retains both sets of local trivializations.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- Product transition units on the intersection refinement of two covers. -/
abbrev Cocycle.product {X : Scheme} (c d : Cocycle X) : Cocycle X where
  I := c.I × d.I
  opens i := c.opens i.1 ⊓ d.opens i.2
  covers x := by
    obtain ⟨i, hi⟩ := c.covers x
    obtain ⟨j, hj⟩ := d.covers x
    exact ⟨(i, j), hi, hj⟩
  value i j V hi hj :=
    c.value i.1 j.1 V (hi.trans inf_le_left) (hj.trans inf_le_left) *
      d.value i.2 j.2 V (hi.trans inf_le_right) (hj.trans inf_le_right)
  restrict i j V W hWi hWj hVi hVj hWV := by
    rw [map_mul, c.restrict, d.restrict]
  identity i V h := by rw [c.identity, d.identity, one_mul]
  cocycle i j k V hi hj hk := by
    calc
      _ = (c.value i.1 j.1 V _ _ * c.value j.1 k.1 V _ _) *
        (d.value i.2 j.2 V _ _ * d.value j.2 k.2 V _ _) := by ac_rfl
      _ = _ := by rw [c.cocycle, d.cocycle]

end HodgeLean.Foundations.Curves.Picard.LineBundles
