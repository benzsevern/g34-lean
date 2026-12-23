module

public import Mathlib.Algebra.Module.Equiv.Basic

@[expose] public section

/-! # Surjective maps in specified rank-one coordinates -/
noncomputable section
set_option maxHeartbeats 200000
namespace HodgeLean.Foundations.LefschetzOneOne

/-- A surjective linear arrow between specified rank-one modules over a commutative ring is injective. -/
theorem rankOne_injective_of_surjective {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (eM : M ≃ₗ[R] R) (eN : N ≃ₗ[R] R) (f : M →ₗ[R] N)
    (hf : Function.Surjective f) : Function.Injective f := by
  let a := eN (f (eM.symm 1))
  have hc (m : M) : eN (f m) = eM m * a := by
    have hm : eM m • eM.symm 1 = m := by
      apply eM.injective
      rw [eM.map_smul, eM.apply_symm_apply]
      exact mul_one _
    conv_lhs => rw [← hm]
    rw [f.map_smul, eN.map_smul]
    rfl
  obtain ⟨m, hm⟩ := hf (eN.symm 1)
  have hba : eM m * a = 1 := by rw [← hc, hm, eN.apply_symm_apply]
  intro v w hvw
  apply eM.injective
  have h := congrArg eN hvw
  rw [hc, hc] at h
  calc
    eM v = eM v * (a * eM m) := by rw [mul_comm a, hba, mul_one]
    _ = (eM v * a) * eM m := (mul_assoc _ _ _).symm
    _ = (eM w * a) * eM m := congrArg (fun t : R ↦ t * eM m) h
    _ = eM w := by rw [mul_assoc, mul_comm a, hba, mul_one]

#print axioms rankOne_injective_of_surjective
end HodgeLean.Foundations.LefschetzOneOne
