module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.RationalLogIncrement

@[expose] public section

/-! Multiplication of actual punctured-plane paths and addition of normalized logarithmic increments. -/
noncomputable section
set_option maxHeartbeats 200000
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The pointwise product of actual continuous paths in the punctured complex line.
Source: Voisin I, Theorem 11.30, the multiplicative target of the normalized exponential. -/
def puncturedPathProduct (γ δ : C(unitInterval, {z : ℂ // z ≠ 0})) :
    C(unitInterval, {z : ℂ // z ≠ 0}) :=
  ⟨fun t => ⟨(γ t).val * (δ t).val, mul_ne_zero (γ t).property (δ t).property⟩,
    Continuous.subtype_mk
      ((continuous_subtype_val.comp γ.continuous).mul
        (continuous_subtype_val.comp δ.continuous)) _⟩

/-- Multiplication of actual punctured-plane paths adds their normalized logarithmic increments.
Source: Voisin I, Theorem 11.30; Complex.exp_add. -/
theorem normalizedLogIncrement_product (γ δ : C(unitInterval, {z : ℂ // z ≠ 0})) :
    normalizedLogIncrement (puncturedPathProduct γ δ) =
      normalizedLogIncrement γ + normalizedLogIncrement δ := by
  let f : C(unitInterval, ℂ) :=
    ⟨fun t => normalizedLogPathLift γ t + normalizedLogPathLift δ t,
      (normalizedLogPathLift γ).continuous.add (normalizedLogPathLift δ).continuous⟩
  have hf : normalizedExpCover ∘ f = puncturedPathProduct γ δ := by
    funext t
    apply Subtype.ext
    change Complex.exp ((2 * Real.pi * Complex.I) *
      (normalizedLogPathLift γ t + normalizedLogPathLift δ t)) = (γ t).val * (δ t).val
    rw [mul_add, Complex.exp_add]
    exact congrArg₂ (fun a b : ℂ => a * b)
      (congrArg Subtype.val (congrFun (normalizedLogPathLift_lifts γ) t))
      (congrArg Subtype.val (congrFun (normalizedLogPathLift_lifts δ) t))
  rw [normalizedLogIncrement_of_lift _ f hf]
  change (normalizedLogPathLift γ 1 + normalizedLogPathLift δ 1) -
      (normalizedLogPathLift γ 0 + normalizedLogPathLift δ 0) = _
  dsimp only [normalizedLogIncrement]
  ring

/-- Pointwise path multiplication retains literal additivity after rational coefficient transport.
Source: Voisin I, Theorem 11.31; Bredon, Sheaf Theory, III.1. -/
theorem rationalLogIncrement_product (γ δ : C(unitInterval, {z : ℂ // z ≠ 0})) :
    rationalLogIncrement (puncturedPathProduct γ δ) =
      rationalLogIncrement γ + rationalLogIncrement δ := by
  rw [rationalLogIncrement, normalizedLogIncrement_product, map_add]
  rfl

#print axioms rationalLogIncrement_product
#print axioms normalizedLogIncrement_product
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
