module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower

@[expose] public section


noncomputable section
open scoped TensorProduct
namespace HodgeLean.Foundations.Abdulali

/-- Extending a full rational subspace contains every complexified vector.
Source: scalar extension of vector spaces. -/
theorem mem_complex_span_of_eq_top {V : Type*} [AddCommGroup V] [Module ℚ V]
    (P : Submodule ℚ V) (h : P = ⊤) (v : ℂ ⊗[ℚ] V) : v ∈ P.baseChange ℂ := by
  subst P
  rw [Submodule.baseChange_top]
  exact Submodule.mem_top

end HodgeLean.Foundations.Abdulali
