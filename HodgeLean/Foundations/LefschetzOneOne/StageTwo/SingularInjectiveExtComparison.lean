module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingularInjectiveQuotientMap
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass

@[expose] public section

/-! Actual quotient extension classes under the fixed singular-to-injective comparison. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The actual singular quotient extension is the pullback of the fixed injective quotient extension along the actual induced quotient map.
Source: Bredon, Sheaf Theory, III.1; Weibel, An Introduction to Homological Algebra, §3.4. -/
theorem singularQuotientExt_injective (T : TopCat.{0})
    [HasExt.{0} (TopCat.Sheaf AddCommGrpCat T)]
    (hT : ∀ (x : T) (V : Opens T), x ∈ V →
      ∃ W : Opens T, x ∈ W ∧ ContractibleSpace W ∧ W ≤ V) :
    ShortComplex.ShortExact.extClass.{0} (singularZeroQuotient_shortExact T) =
      (Abelian.Ext.mk₀.{0} (singularInjectiveZeroQuotientMap T hT).τ₃).comp
        (ShortComplex.ShortExact.extClass.{0} (injectiveZeroQuotient_shortExact T))
          (zero_add 1) := by
  have h := ShortComplex.ShortExact.extClass_naturality.{0}
    (singularZeroQuotient_shortExact T) (injectiveZeroQuotient_shortExact T)
    (singularInjectiveZeroQuotientMap T hT)
  simpa only [singularInjectiveZeroQuotientMap, Abelian.Ext.comp_mk₀_id] using h

#print axioms singularQuotientExt_injective
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
