module

public import HodgeLean.Foundations.Program.MonodromyLinearDefs
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.RingTheory.Nilpotent.Exp
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.RingTheory.PowerSeries.Log

/-! # Supporting algebra for E1 monodromy logarithms -/

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

theorem e1_la1_nilpotent_pow_finrank_eq_zero {x : Module.End K V} (hx : IsNilpotent x) :
    x ^ Module.finrank K V = 0 := by
  rw [← @Polynomial.aeval_X_pow K (Module.End K V) _ _ _ x,
    ← hx.charpoly_eq_X_pow_finrank, LinearMap.aeval_self_charpoly]

local instance e1_la1_moduleRatEnd : Module ℚ (Module.End K V) :=
  Module.compHom _ ((algebraMap K (Module.End K V)).comp (algebraMap ℚ K))

theorem e1_la1_expNil_eq_exp {x : Module.End K V} (hx : IsNilpotent x) :
    e1_expNil x = IsNilpotent.exp x := by
  rw [IsNilpotent.exp_eq_sum (e1_la1_nilpotent_pow_finrank_eq_zero hx)]
  unfold e1_expNil
  apply Finset.sum_congr rfl
  intro i hi
  change ((i.factorial : K)⁻¹) • x ^ i =
    (algebraMap K (Module.End K V)) (algebraMap ℚ K ((i.factorial : ℚ)⁻¹)) * x ^ i
  rw [Algebra.smul_def]
  simp

end HodgeLean.Foundations.Program
