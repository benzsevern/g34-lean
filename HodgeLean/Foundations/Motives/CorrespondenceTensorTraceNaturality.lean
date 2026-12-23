module

public import Mathlib.LinearAlgebra.TensorProduct.Associator

@[expose] public section

/-! # Right-factor naturality of the actual tensor trace formula
-/
noncomputable section
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Contracting a tensor by a first-factor functional commutes with an
arbitrary actual linear map in the second factor.
Source: the universal property of the tensor product; Hatcher, §3.2. -/
theorem tensor_trace_map_right {K V W W' : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']
    (τ : V →ₗ[K] K) (g : W →ₗ[K] W') (v : V ⊗[K] W) :
    g ((TensorProduct.lid K W) (TensorProduct.map τ LinearMap.id v)) =
      (TensorProduct.lid K W')
        (TensorProduct.map τ LinearMap.id (TensorProduct.map LinearMap.id g v)) := by
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul u v =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul, map_smul]
  | add u v hu hv => simp only [map_add, hu, hv]

end HodgeLean.Foundations.Motives
