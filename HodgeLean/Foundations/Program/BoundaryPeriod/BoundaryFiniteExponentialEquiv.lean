module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoChart

@[expose] public section

/-! # The invertible transport represented by a finite exponential -/
noncomputable section
namespace HodgeLean.Foundations.Program
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]

local instance : Module ℚ (Module.End ℂ E) :=
  Module.compHom _ ((algebraMap ℂ (Module.End ℂ E)).comp (algebraMap ℚ ℂ))

/-- The finite exponential with its actual negative-exponential inverse.
Source: Schmid (4.12), nilpotent exponential transport. -/
def boundary_finiteExponentialEquiv (N : Module.End ℂ E) (hN : IsNilpotent N) :
    E ≃ₗ[ℂ] E where
  toLinearMap := e1_expNil N
  invFun := e1_expNil (-N)
  left_inv x := by
    change (e1_expNil (-N) * e1_expNil N) x = x
    rw [LimitMixedHodgeTop2.expNil_eq_exp hN.neg, LimitMixedHodgeTop2.expNil_eq_exp hN,
      IsNilpotent.exp_neg_mul_exp_self hN]
    rfl
  right_inv x := by
    change (e1_expNil N * e1_expNil (-N)) x = x
    rw [LimitMixedHodgeTop2.expNil_eq_exp hN, LimitMixedHodgeTop2.expNil_eq_exp hN.neg,
      IsNilpotent.exp_mul_exp_neg_self hN]
    rfl

#print axioms boundary_finiteExponentialEquiv
end HodgeLean.Foundations.Program
