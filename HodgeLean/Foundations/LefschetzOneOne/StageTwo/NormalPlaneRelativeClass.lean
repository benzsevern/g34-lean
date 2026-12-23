module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.NormalPlaneRelativeCocycle
public import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.FundamentalClass
public import HodgeLean.RealDefs.FundamentalClass.Augmentation

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The actual relative logarithmic cocycle in the fixed relative cochain complex.
Source: Bredon, Sheaf Theory, III.1; Mathlib HomologicalComplex.cyclesMk. -/
def normalPlaneRelativeLogarithmicCycle :
    (RelativeCochainComplex ℚ (puncturedPair ℝ 2)).cycles 2 :=
  (RelativeCochainComplex ℚ (puncturedPair ℝ 2)).cyclesMk
    normalPlaneRelativeLogarithmicCochain 3 ((ComplexShape.up ℕ).next_eq' rfl)
    normalPlaneRelativeLogarithmicCochain_cocycle

/-- The specified relative cycle retains its actual descended cochain under inclusion.
Source: Mathlib HomologicalComplex.i_cyclesMk. -/
theorem normalPlaneRelativeLogarithmicCycle_ι :
    (RelativeCochainComplex ℚ (puncturedPair ℝ 2)).iCycles 2
      normalPlaneRelativeLogarithmicCycle = normalPlaneRelativeLogarithmicCochain :=
  (RelativeCochainComplex ℚ (puncturedPair ℝ 2)).i_cyclesMk _ 3
    ((ComplexShape.up ℕ).next_eq' rfl) normalPlaneRelativeLogarithmicCochain_cocycle

/-- The actual relative logarithmic class determined by the retained ambient extension.
Source: Bredon, Sheaf Theory, III.1. -/
def normalPlaneRelativeLogarithmicClass : RelativeCohomology ℚ (puncturedPair ℝ 2) 2 :=
  (RelativeCochainComplex ℚ (puncturedPair ℝ 2)).homologyπ 2
    normalPlaneRelativeLogarithmicCycle

/-- The actual relative logarithmic class pairs to positive one with the specified standard real normal fundamental class.
Source: Voisin I, Theorem 11.31; HodgeLean.RealDefs.linearDualHomologyEquiv_homologyπ_homologyπ. -/
theorem normalPlaneRelativeLogarithmicClass_normalization :
    relativeCohomologyEquivDualHomology ℚ (puncturedPair ℝ 2) 2
      normalPlaneRelativeLogarithmicClass (standardLocalClass ℚ 2) = 1 := by
  change HomologicalComplex.linearDualHomologyEquiv
    ((relativeChainFunctor ℚ).obj (puncturedPair ℝ 2)) 2
      ((RelativeCochainComplex ℚ (puncturedPair ℝ 2)).homologyπ 2
        normalPlaneRelativeLogarithmicCycle)
      (((relativeChainFunctor ℚ).obj (puncturedPair ℝ 2)).homologyπ 2
        ((standardLocalCycle ℚ 2).hom 1)) = 1
  rw [HodgeLean.RealDefs.linearDualHomologyEquiv_homologyπ_homologyπ,
    normalPlaneRelativeLogarithmicCycle_ι]
  have h := ConcreteCategory.congr_hom (standardLocalCycle_inclusion ℚ 2) 1
  change ((relativeChainFunctor ℚ).obj (puncturedPair ℝ 2)).iCycles 2
    ((standardLocalCycle ℚ 2).hom 1) = (standardLocalChain ℚ 2).hom 1 at h
  rw [h]
  exact normalPlaneRelativeLogarithmicCochain_simplex

#print axioms normalPlaneRelativeLogarithmicClass_normalization
#print axioms normalPlaneRelativeLogarithmicCycle_ι
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
