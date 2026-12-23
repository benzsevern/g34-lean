module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.LogarithmicRawOneClass
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.NormalizedLogIncrementProduct

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace Convexity
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The literal pointwise product of two actual nonzero continuous complex coordinates.
Source: Voisin I, Theorem 11.30, the multiplicative target of the normalized exponential. -/
def continuousPuncturedProduct {T : Type*} [TopologicalSpace T]
    (a b : C(T, {z : ℂ // z ≠ 0})) : C(T, {z : ℂ // z ≠ 0}) :=
  ⟨fun t => ⟨(a t).val * (b t).val, mul_ne_zero (a t).property (b t).property⟩,
    Continuous.subtype_mk ((continuous_subtype_val.comp a.continuous).mul
      (continuous_subtype_val.comp b.continuous)) _⟩

/-- Multiplication of actual nonzero continuous coordinates adds their specified raw logarithmic one-cochains.
Source: Voisin I, Theorem 11.31; rationalLogIncrement_product. -/
theorem logarithmicRawOneCochain_continuous_product (T : TopCat.{0}) (U : Opens T)
    (a b : C(U, {z : ℂ // z ≠ 0})) :
    logarithmicRawOneCochain T U (continuousPuncturedProduct a b) =
      logarithmicRawOneCochain T U a + logarithmicRawOneCochain T U b := by
  apply (singularCochainEquivSimplexFunction ℚ T (Opposite.op U) 1).injective
  funext σ
  change singularCochainToSimplexFunction ℚ T (Opposite.op U) 1
      (logarithmicRawOneCochain T U (continuousPuncturedProduct a b)) σ =
    singularCochainToSimplexFunction ℚ T (Opposite.op U) 1
      (logarithmicRawOneCochain T U a) σ +
    singularCochainToSimplexFunction ℚ T (Opposite.op U) 1
      (logarithmicRawOneCochain T U b) σ
  rw [logarithmicRawOneCochain_eval, logarithmicRawOneCochain_eval,
    logarithmicRawOneCochain_eval]
  let p := ((TopCat.toSSetObjEquiv ((Opens.toTopCat T).obj U)
    (Opposite.op (SimplexCategory.mk 1))) σ).comp (toContinuousMap StdSimplex.homeomorphI.symm)
  change rationalLogIncrement (puncturedPathProduct (a.comp p) (b.comp p)) =
    rationalLogIncrement (a.comp p) + rationalLogIncrement (b.comp p)
  exact rationalLogIncrement_product _ _

/-- Multiplication of actual continuous nonzero coordinates adds their specified logarithmic cycles.
Source: Bredon, Sheaf Theory, III.1; logarithmicRawOneCochain_continuous_product. -/
theorem logarithmicRawOneCycle_continuous_product (T : TopCat.{0}) (U : Opens T)
    (a b : C(U, {z : ℂ // z ≠ 0})) :
    logarithmicRawOneCycle T U (continuousPuncturedProduct a b) =
      logarithmicRawOneCycle T U a + logarithmicRawOneCycle T U b := by
  let K := openRawSingularCochainComplex ℚ T U
  apply (AddCommGrpCat.mono_iff_injective (K.iCycles 1)).mp inferInstance
  have h := (K.iCycles 1).hom.map_add
    (logarithmicRawOneCycle T U a) (logarithmicRawOneCycle T U b)
  rw [h, logarithmicRawOneCycle_ι, logarithmicRawOneCycle_ι, logarithmicRawOneCycle_ι]
  exact logarithmicRawOneCochain_continuous_product T U a b

/-- Multiplication of actual continuous nonzero coordinates adds their specified logarithmic cohomology classes.
Source: Bredon, Sheaf Theory, III.1; logarithmicRawOneCycle_continuous_product. -/
theorem logarithmicRawOneClass_continuous_product (T : TopCat.{0}) (U : Opens T)
    (a b : C(U, {z : ℂ // z ≠ 0})) :
    logarithmicRawOneClass T U (continuousPuncturedProduct a b) =
      logarithmicRawOneClass T U a + logarithmicRawOneClass T U b := by
  change (openRawSingularCochainComplex ℚ T U).homologyπ 1
    (logarithmicRawOneCycle T U (continuousPuncturedProduct a b)) = _
  rw [logarithmicRawOneCycle_continuous_product]
  exact ((openRawSingularCochainComplex ℚ T U).homologyπ 1).hom.map_add _ _

#print axioms logarithmicRawOneClass_continuous_product
#print axioms logarithmicRawOneCycle_continuous_product
#print axioms logarithmicRawOneCochain_continuous_product
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
