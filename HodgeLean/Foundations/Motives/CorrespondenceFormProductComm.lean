module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamFormProduct

@[expose] public section

/-! # Graded commutation of actual algebraic forms
-/
noncomputable section
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Actual homogeneous algebraic forms commute with the degree sign. -/
theorem deRhamForm_mul_anticomm {A : Type} [CommRing A] [Algebra ℂ A]
    {p q : ℕ} (a : Algebra.DeRham.Form ℂ A p) (b : Algebra.DeRham.Form ℂ A q) :
    (a : Algebra.DeRham.ExtAlg ℂ A) * b =
      ((-1 : ℤˣ) ^ (q * p)) • ((b : Algebra.DeRham.ExtAlg ℂ A) * a) := by
  have ha : a ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A p)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  have hb : b ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A q)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction ha using Submodule.span_induction with
  | mem a ha =>
      obtain ⟨m, rfl⟩ := ha
      induction hb using Submodule.span_induction with
      | mem b hb =>
          obtain ⟨n, rfl⟩ := hb
          simp only [exteriorPower.ιMulti_apply_coe]
          exact ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm A m n
      | zero => simp only [ZeroMemClass.coe_zero, mul_zero, zero_mul, smul_zero]
      | add b c _ _ hb hc =>
          simp only [Submodule.coe_add, mul_add, add_mul, smul_add, hb, hc]
      | smul c b _ hb =>
          rw [SetLike.val_smul, mul_smul_comm, smul_mul_assoc, hb, smul_comm]
  | zero => simp only [ZeroMemClass.coe_zero, mul_zero, zero_mul, smul_zero]
  | add a c _ _ ha hc =>
      simp only [Submodule.coe_add, mul_add, add_mul, smul_add, ha, hc]
  | smul c a _ ha =>
      rw [SetLike.val_smul, smul_mul_assoc, mul_smul_comm, ha, smul_comm]

end HodgeLean.Foundations.Motives
