module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingularPresheafCoefficients

@[expose] public section

/-! Literal simplex values of constant singular zero-cochains. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace Opposite
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- The constant zero-cochain has its specified value on every zero-simplex.
Source: Hatcher, Algebraic Topology, §3.1. -/
theorem constantZero_simplex_value (R : Type) [CommRing R] (X : TopCat.{0})
    (U : (Opens X)ᵒᵖ) (r : R) :
    singularCochainToSimplexFunction R X U 0 (constantSingularZeroCochain R X U r) =
      fun _ => r := by
  funext s
  let T := TopCat.toSSet.obj ((Opens.toTopCat X).obj U.unop)
  have h := ConcreteCategory.congr_hom
    (ιChainComplex_comp_simplicialZeroAugmentation R T s) (1 : R)
  change r * (simplicialZeroAugmentation R T).hom
    ((T.ιChainComplex (R := ModuleCat.of R R) s).hom 1) = r
  have he : (simplicialZeroAugmentation R T).hom
      ((T.ιChainComplex (R := ModuleCat.of R R) s).hom 1) = 1 := h
  rw [he, mul_one]

#print axioms constantZero_simplex_value
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
