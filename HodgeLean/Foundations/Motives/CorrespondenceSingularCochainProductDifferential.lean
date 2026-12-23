module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularCochainProductCast

@[expose] public section

/-! # The signed differential of indexed Alexander--Whitney multiplication
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Simplicial
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The existing cochain product satisfies the indexed total-complex sign convention. -/
theorem singularCochainProductOf_differential (R : Type) [CommRing R] (Y : TopCat.{0})
    (p q : ℕ) (a : Cochain R (TopCat.toSSet.obj Y) p) (b : Cochain R (TopCat.toSSet.obj Y) q) :
    coboundary R (p + q) (singularCochainProductOf R Y rfl a b) =
      ((-1 : ℤˣ) ^ p) • singularCochainProductOf R Y
        (by omega : p + (q + 1) = p + q + 1) a (coboundary R q b) +
      singularCochainProductOf R Y (by omega : (p + 1) + q = p + q + 1)
        (coboundary R p a) b := by
  change coboundary R (p + q) (HodgeLean.Foundations.Singular.cupCochain Y p q a b) =
    ((-1 : ℤˣ) ^ p) • HodgeLean.Foundations.Singular.cupCochain Y p (q + 1) a (coboundary R q b) +
      singularCochainProductOf R Y (by omega : (p + 1) + q = p + q + 1) (coboundary R p a) b
  rw [singularCochainProductOf_eq_comp]
  change coboundary R (p + q) (HodgeLean.Foundations.Singular.cupCochain Y p q a b) =
    ((-1 : ℤˣ) ^ p) • HodgeLean.Foundations.Singular.cupCochain Y p (q + 1) a (coboundary R q b) +
      (HodgeLean.Foundations.Singular.cupCochain Y (p + 1) q (coboundary R p a) b).comp
        (reassocChain R p q)
  have hs (c : Cochain R (TopCat.toSSet.obj Y) (p + q + 1)) :
      ((-1 : ℤˣ) ^ p) • c = (-1 : R) ^ p • c := by
    rw [Units.smul_def, Units.val_pow_eq_pow_val]
    change ((-1 : ℤ) ^ p) • c = (-1 : R) ^ p • c
    rw [← Int.cast_smul_eq_zsmul (R := R)]
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [hs]
  exact (HodgeLean.Foundations.Singular.coboundary_cupCochain Y p q a b).trans (add_comm _ _)

end HodgeLean.Foundations.Motives
