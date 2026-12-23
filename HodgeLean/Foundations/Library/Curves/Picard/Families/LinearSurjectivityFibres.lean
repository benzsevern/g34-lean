module

public import HodgeLean.Foundations.Library.Curves.Picard.Families.LinearSurjectivityOpen

@[expose] public section

/-! # Detecting surjectivity by all parameter residue fields
-/

noncomputable section
namespace HodgeLean.Foundations.Curves.Picard.Families
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000

/-- A linear map with finite target is surjective exactly when all residue-field fibres are.
Source: Mathlib, Module.support_eq_empty_iff; linear_lTensor_surjective_iff_coker_subsingleton. -/
theorem linear_surjective_iff_residueField_surjective {R M N : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Finite R N] (φ : M →ₗ[R] N) :
    Function.Surjective φ ↔ ∀ p : PrimeSpectrum R,
      Function.Surjective (φ.lTensor p.asIdeal.ResidueField) := by
  constructor
  · intro h p
    exact φ.lTensor_surjective _ h
  · intro h
    have he : Module.support R (N ⧸ φ.range) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p
      rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct]
      exact not_nontrivial_iff_subsingleton.mpr
        ((linear_lTensor_surjective_iff_coker_subsingleton φ p.asIdeal.ResidueField).mp (h p))
    haveI : Subsingleton (N ⧸ φ.range) := Module.support_eq_empty_iff.mp he
    intro x
    have hx : φ.range.mkQ x = 0 := Subsingleton.elim _ _
    exact (Submodule.Quotient.mk_eq_zero φ.range).mp hx

end HodgeLean.Foundations.Curves.Picard.Families
