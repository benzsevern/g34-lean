module

public import HodgeLean.Foundations.Library.Curves.Picard.Families.LocalPowerBasis
public import Mathlib.RingTheory.LocalRing.Module

@[expose] public section

/-! # Extending residue-field generators to parameter neighbourhoods
-/

noncomputable section
open TensorProduct
namespace HodgeLean.Foundations.Curves.Picard.Families
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000

theorem stalk_surjective_of_residueField_surjective {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R N]
    (φ : M →ₗ[R] N) (p : Ideal R) [p.IsPrime]
    (hp : Function.Surjective (φ.lTensor p.ResidueField)) :
    Function.Surjective (LocalizedModule.map p.primeCompl φ) := by
  have hz : (φ.range.mkQ).comp φ = 0 := by
    ext x
    exact (Submodule.Quotient.mk_eq_zero φ.range).mpr ⟨x, rfl⟩
  haveI : Subsingleton (p.ResidueField ⊗[R] (N ⧸ φ.range)) := by
    apply subsingleton_of_forall_eq 0
    intro z
    obtain ⟨y, rfl⟩ := (φ.range.mkQ).lTensor_surjective p.ResidueField
      (Submodule.mkQ_surjective _) z
    obtain ⟨x, rfl⟩ := hp y
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hz]
    simp
  rw [LinearMap.localizedMap_surjective_iff_subsingleton_localized_coker]
  apply (Module.notMem_support_iff (R := R) (M := N ⧸ φ.range) (p := ⟨p, inferInstance⟩)).mp
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct]
  exact not_nontrivial_iff_subsingleton.mpr inferInstance

end HodgeLean.Foundations.Curves.Picard.Families
