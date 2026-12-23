module

public import HodgeLean.Foundations.Library.Singular.RationalProductCup

@[expose] public section

/-! # Additive induction on actual singular projection cups
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
open scoped TensorProduct DirectSum
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- An additive property of actual product cohomology follows from its values
on ordered projection cups, with only the first factor required to be finite. -/
theorem singularProductCohomology_induction (X Y : TopCat.{0})
    (hX : ∀ i : ℕ, Module.Finite ℚ (Cohomology ℚ X i))
    (n : ℕ) (P : Cohomology ℚ (TopCat.of (X × Y)) n → Prop)
    (hzero : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hcup : ∀ (p q : ℕ) (h : p + q = n)
      (a : Cohomology ℚ X p) (b : Cohomology ℚ Y q),
      P (cup (TopCat.of (X × Y)) h
        (cohomologyMap ℚ p (productFirst X Y) a)
        (cohomologyMap ℚ q (productSecond X Y) b)))
    (a : Cohomology ℚ (TopCat.of (X × Y)) n) : P a := by
  obtain ⟨v, rfl⟩ := (rationalProductCohomologyEquiv X Y hX n).surjective a
  induction v using DirectSum.induction_on with
  | zero => simpa only [map_zero] using hzero
  | add x y hx hy => simpa only [map_add] using hadd _ _ hx hy
  | of t v =>
    obtain ⟨⟨p, q⟩, ht⟩ := t
    have hn : p + q = n := Finset.HasAntidiagonal.mem_antidiagonal.mp ht
    subst n
    induction v using TensorProduct.induction_on with
    | zero => simpa only [map_zero] using hzero
    | add x y hx hy => simpa only [map_add] using hadd _ _ hx hy
    | tmul x y =>
      exact Eq.mpr (congrArg P (rationalProductCohomologyEquiv_tmul X Y hX p q x y))
        (hcup p q rfl x y)

end HodgeLean.Foundations.Motives
