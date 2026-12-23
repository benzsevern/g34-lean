module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSmallCochainEquivalence
public import HodgeConjecture.Mathlib.Algebra.Homology.KernelAcyclic

@[expose] public section

/-! Acyclicity of integral cochains vanishing on cover-small chains. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- Integral cochains vanishing on all chains subordinate to an open cover form an acyclic complex.
Source: Hatcher, Algebraic Topology, Proposition 2.21 and §3.1. -/
theorem smallCochainKernel_acyclic {ι : Type} (X : TopCat.{0}) (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = Set.univ) :
    (kernel (smallCochainRestriction X U)).Acyclic := by
  letI : Epi (smallCochainRestriction X U) :=
    HomologicalComplex.epi_of_epi_f _ fun n =>
      (ModuleCat.epi_iff_surjective _).mpr (smallCochainRestriction_surjective X U n)
  letI : QuasiIso (smallCochainRestriction X U) := by
    rw [← smallCochainHomotopyEquiv_hom X U hU hcover]
    infer_instance
  exact HomologicalComplex.kernel_acyclic_of_epi_of_quasiIso _

#print axioms smallCochainKernel_acyclic
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
