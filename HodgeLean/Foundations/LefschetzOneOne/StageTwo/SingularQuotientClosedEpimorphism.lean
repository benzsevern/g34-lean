module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingularQuotientClosedOne
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.CochainResolution

@[expose] public section

/-! Actual local singular primitives give epimorphy onto closed rational one-cochains. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- A contractible open basis identifies every local closed rational one-cochain with a zero-cochain class.
Source: Bredon, Sheaf Theory, second edition, III.1. -/
theorem singularQuotientClosedOne_epi (T : TopCat.{0})
    (hT : ∀ (x : T) (V : Opens T), x ∈ V →
      ∃ W : Opens T, x ∈ W ∧ ContractibleSpace W ∧ W ≤ V) :
    Epi (singularQuotientClosedOne T) := by
  let a := constantsToSingularCochainSheafComplex ℚ T
  haveI : QuasiIso a := constantsToSingularCochainSheafComplex_quasiIso_of_contractibleOpenBasis ℚ hT
  have hex : (singularCochainSheafComplex ℚ T).ExactAt 1 :=
    (quasiIsoAt_iff_exactAt a 1 (CochainComplex.exactAt_succ_single_obj _ 0)).mp inferInstance
  let S := (singularCochainSheafComplex ℚ T).sc' 0 1 2
  have hS : S.Exact :=
    (HomologicalComplex.exactAt_iff' (K := singularCochainSheafComplex ℚ T)
      (i := 0) (j := 1) (k := 2) (by simp) (by simp)).mp hex
  haveI : Epi (Limits.kernel.lift S.g S.f S.zero) := hS.epi_kernelLift
  have he : (singularZeroQuotientSequence T).g ≫ singularQuotientClosedOne T =
      Limits.kernel.lift S.g S.f S.zero := by
    apply (cancel_mono (Limits.kernel.ι S.g)).mp
    change ((singularZeroQuotientSequence T).g ≫ singularQuotientClosedOne T) ≫
      Limits.kernel.ι (singularCochainSheafCoboundary ℚ T 1) =
      Limits.kernel.lift (singularCochainSheafCoboundary ℚ T 1)
        (singularCochainSheafCoboundary ℚ T 0) S.zero ≫
          Limits.kernel.ι (singularCochainSheafCoboundary ℚ T 1)
    rw [Category.assoc, singularQuotientClosedOne_ι, singularZeroQuotient_comp_one,
      Limits.kernel.lift_ι]
  haveI : Epi ((singularZeroQuotientSequence T).g ≫ singularQuotientClosedOne T) := by
    rw [he]
    infer_instance
  exact epi_of_epi (singularZeroQuotientSequence T).g (singularQuotientClosedOne T)

#print axioms singularQuotientClosedOne_epi
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
