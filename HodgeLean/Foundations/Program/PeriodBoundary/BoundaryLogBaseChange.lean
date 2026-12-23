module

public import HodgeLean.Foundations.Program.LimitMixedHodgeTop2

@[expose] public section

/-! # Base change of finite unipotent logarithms -/
noncomputable section
namespace HodgeLean.Foundations.Program

/-- The finite logarithm commutes with scalar extension, retaining its full
finite-dimensional source and the specified endomorphism.
Source: Schmid, Invent. Math. 22 (1973), §4, the finite logarithm polynomial. -/
theorem boundary_logUnipotent_baseChange
    {K A W : Type*} [Field K] [Field A] [Algebra K A]
    [AddCommGroup W] [Module K W] [Module.Finite K W] (T : Module.End K W) :
    (e1_logUnipotent T).baseChange A = e1_logUnipotent (T.baseChange A) := by
  classical
  unfold e1_logUnipotent
  rw [Module.finrank_baseChange]
  induction Finset.range (Module.finrank K W) using Finset.induction_on with
  | empty => simp [LinearMap.baseChange_zero]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, LinearMap.baseChange_add, ih, Finset.sum_insert hj,
      LinearMap.baseChange_smul, LinearMap.baseChange_pow,
      LinearMap.baseChange_sub, LinearMap.baseChange_one]
    congr 1
    simp only [Algebra.smul_def]
    have hs : (algebraMap K A) ((-1 : K) ^ j / (j + 1)) = (-1 : A) ^ j / (j + 1) := by simp
    rw [← hs, IsScalarTower.algebraMap_apply K A]

#print axioms boundary_logUnipotent_baseChange
end HodgeLean.Foundations.Program
