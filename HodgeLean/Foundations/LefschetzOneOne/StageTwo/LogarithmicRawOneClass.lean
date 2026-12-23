module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.LogarithmicRawCocycle
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Sheaf.CochainOpenSections
public import Mathlib.Algebra.Homology.ConcreteCategory

@[expose] public section

/-! Actual raw singular cycles and cohomology classes of normalized logarithmic cochains. -/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo
local instance : HasForget₂ AddCommGrpCat.{0} Ab.{0} where
  forget₂ := 𝟭 _
  forget_comp := rfl
local instance : (forget₂ AddCommGrpCat.{0} Ab.{0}).Additive :=
  inferInstanceAs (Functor.Additive (𝟭 AddCommGrpCat.{0}))
local instance : (forget₂ AddCommGrpCat.{0} Ab.{0}).PreservesHomology :=
  inferInstanceAs (Functor.PreservesHomology (𝟭 AddCommGrpCat.{0}))

/-- Retain the actual logarithmic cochain as a cycle of the fixed raw singular cochain complex.
Source: Bredon, Sheaf Theory, III.1; Mathlib HomologicalComplex.cyclesMk. -/
def logarithmicRawOneCycle (T : TopCat.{0}) (U : Opens T)
    (u : C(U, {z : ℂ // z ≠ 0})) : (openRawSingularCochainComplex ℚ T U).cycles 1 :=
  (openRawSingularCochainComplex ℚ T U).cyclesMk (logarithmicRawOneCochain T U u) 2 ((ComplexShape.up ℕ).next_eq' rfl)
    (logarithmicRawOneCochain_coboundary T U u)

/-- The specified raw logarithmic cycle retains the literal original one-cochain under cycle inclusion.
Source: Mathlib HomologicalComplex.i_cyclesMk. -/
theorem logarithmicRawOneCycle_ι (T : TopCat.{0}) (U : Opens T)
    (u : C(U, {z : ℂ // z ≠ 0})) :
    (openRawSingularCochainComplex ℚ T U).iCycles 1 (logarithmicRawOneCycle T U u) =
      logarithmicRawOneCochain T U u :=
  (openRawSingularCochainComplex ℚ T U).i_cyclesMk _ 2 ((ComplexShape.up ℕ).next_eq' rfl)
    (logarithmicRawOneCochain_coboundary T U u)

/-- The actual raw singular degree-one class of the specified normalized logarithmic cochain.
Source: Bredon, Sheaf Theory, III.1. -/
def logarithmicRawOneClass (T : TopCat.{0}) (U : Opens T)
    (u : C(U, {z : ℂ // z ≠ 0})) : (openRawSingularCochainComplex ℚ T U).homology 1 :=
  (openRawSingularCochainComplex ℚ T U).homologyπ 1 (logarithmicRawOneCycle T U u)

#print axioms logarithmicRawOneCycle
#print axioms logarithmicRawOneCycle_ι
#print axioms logarithmicRawOneClass
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
