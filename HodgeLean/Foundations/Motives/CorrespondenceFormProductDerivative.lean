module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamFormProduct

@[expose] public section

/-! # The degree sign in the actual exterior derivative
-/
noncomputable section
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- The exterior involution acts on a pure wedge by its degree sign. -/
theorem deRham_involute_ιMulti {A : Type} [CommRing A] [Algebra ℂ A] :
    ∀ (p : ℕ) (v : Fin p → Ω[A⁄ℂ]),
      CliffordAlgebra.involute (ExteriorAlgebra.ιMulti A p v) =
        ((-1 : ℤˣ) ^ p) • ExteriorAlgebra.ιMulti A p v
  | 0, v => by simp only [ExteriorAlgebra.ιMulti_zero_apply, map_one, pow_zero, one_smul]
  | p + 1, v => by
      rw [ExteriorAlgebra.ιMulti_succ_apply, map_mul, CliffordAlgebra.involute_ι,
        deRham_involute_ιMulti p, neg_mul, mul_smul_comm, pow_succ, mul_smul,
        Units.neg_smul, one_smul, smul_neg]

/-- The involution on actual homogeneous algebraic forms is the degree sign. -/
theorem deRhamForm_involute {A : Type} [CommRing A] [Algebra ℂ A]
    {p : ℕ} (a : Algebra.DeRham.Form ℂ A p) :
    CliffordAlgebra.involute (a : Algebra.DeRham.ExtAlg ℂ A) =
      ((-1 : ℤˣ) ^ p) • (a : Algebra.DeRham.ExtAlg ℂ A) := by
  have ha : a ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A p)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction ha using Submodule.span_induction with
  | mem a ha =>
      obtain ⟨v, rfl⟩ := ha
      rw [exteriorPower.ιMulti_apply_coe]
      exact deRham_involute_ιMulti p v
  | zero => simp only [ZeroMemClass.coe_zero, map_zero, smul_zero]
  | add a b _ _ ha hb =>
      simp only [Submodule.coe_add, map_add, ha, hb, smul_add]
  | smul c a _ ha =>
      rw [SetLike.val_smul, map_smul, ha, smul_comm]

/-- The actual exterior derivative satisfies the signed product rule on homogeneous forms. -/
theorem deRhamFormProduct_extDeriv {A : Type} [CommRing A] [Algebra ℂ A]
    {p q : ℕ} (a : Algebra.DeRham.Form ℂ A p) (b : Algebra.DeRham.Form ℂ A q) :
    Algebra.DeRham.extDeriv ℂ A
        (deRhamFormProduct A p q a b : Algebra.DeRham.ExtAlg ℂ A) =
      ((-1 : ℤˣ) ^ p) •
        ((a : Algebra.DeRham.ExtAlg ℂ A) * Algebra.DeRham.extDeriv ℂ A b) +
      Algebra.DeRham.extDeriv ℂ A a * (b : Algebra.DeRham.ExtAlg ℂ A) := by
  change Algebra.DeRham.extDeriv ℂ A ((a : Algebra.DeRham.ExtAlg ℂ A) * b) = _
  rw [Algebra.DeRham.extDeriv_mul, deRhamForm_involute, smul_mul_assoc]

end HodgeLean.Foundations.Motives
